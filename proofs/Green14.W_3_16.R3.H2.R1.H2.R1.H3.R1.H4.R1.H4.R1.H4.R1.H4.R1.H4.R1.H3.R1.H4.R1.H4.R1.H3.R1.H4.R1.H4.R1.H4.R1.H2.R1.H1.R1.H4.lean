import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4` into 3 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 0), (95, 1), (147, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 0), (151, 1), (145, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 0), (148, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 1), (148, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 0), (151, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 0), (151, 1), (145, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 1), (107, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 1), (107, 1), (131, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 1), (148, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 0), (95, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 0), (95, 1), (147, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 1), (107, 1), (131, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 0), (148, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb1 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb3 : c 115 = 1 := hmem (115, 1) (by decide)
  have hb4 : c 124 = 1 := hmem (124, 1) (by decide)
  have hb5 : c 114 = 1 := hmem (114, 1) (by decide)
  have hb6 : c 125 = 1 := hmem (125, 1) (by decide)
  have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
  have hb8 : c 129 = 0 := hmem (129, 0) (by decide)
  have hb9 : c 97 = 0 := hmem (97, 0) (by decide)
  have hb10 : c 130 = 1 := hmem (130, 1) (by decide)
  have hb11 : c 139 = 1 := hmem (139, 1) (by decide)
  have hb12 : c 133 = 1 := hmem (133, 1) (by decide)
  rcases two (c 136) with hw136_0 | hw136_0
  ·
    rcases two (c 95) with hw95_1 | hw95_1
    ·
      exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 0), (95, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw95_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 147) with hw147_2 | hw147_2
      ·
        exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 0), (95, 1), (147, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw95_1, hw147_2]⟩ hp hq hsym hr hb
      ·
        exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 0), (95, 1), (147, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw95_1, hw147_2]⟩ hp hq hsym hr hb
  ·
    rcases two (c 112) with hw112_1 | hw112_1
    ·
      rcases two (c 151) with hw151_2 | hw151_2
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 0), (151, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw151_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 145) with hw145_3 | hw145_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 0), (151, 1), (145, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw151_2, hw145_3]⟩ hp hq hsym hr hb
        ·
          exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 0), (151, 1), (145, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw151_2, hw145_3]⟩ hp hq hsym hr hb
    ·
      rcases two (c 145) with hw145_2 | hw145_2
      ·
        rcases two (c 111) with hw111_3 | hw111_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw111_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 107) with hw107_4 | hw107_4
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 1), (107, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw111_3, hw107_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 131) with hw131_5 | hw131_5
            ·
              exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 1), (107, 1), (131, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw111_3, hw107_4, hw131_5]⟩ hp hq hsym hr hb
            ·
              exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 0), (111, 1), (107, 1), (131, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw111_3, hw107_4, hw131_5]⟩ hp hq hsym hr hb
      ·
        rcases two (c 109) with hw109_3 | hw109_3
        ·
          rcases two (c 148) with hw148_4 | hw148_4
          ·
            exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 0), (148, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw109_3, hw148_4]⟩ hp hq hsym hr hb
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 0), (148, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw109_3, hw148_4]⟩ hp hq hsym hr hb
        ·
          rcases two (c 148) with hw148_4 | hw148_4
          ·
            exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 1), (148, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw109_3, hw148_4]⟩ hp hq hsym hr hb
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 0), (130, 1), (139, 1), (133, 1), (136, 1), (112, 1), (145, 1), (109, 1), (148, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw136_0, hw112_1, hw145_2, hw109_3, hw148_4]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 116 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 116 238 (0x8100080001000000000000000000000000, 0x404125c760000400000000000000000000000) ∧
    ClosedState 116 238 (0x1000100088001000000000000000000000000, 0x4004925c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100084001000000000000000000000000, 0x4925c768000000000000000000000000000) ∧
    ClosedState 116 238 (0x8000100081001000000000000000000000000, 0x104925c768000000000000000000000000000) ∧
    ClosedState 116 238 (0x8000100080001000000000000000000000000, 0x104925c769000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 130
(br 86
(br 104
(br 148 (k 6 11 0x196b2a1448acaac9b452e6a97a665668e9fdd40b491b4a7aace64b6ab22a5724fcb9bae3461842a3d1f5c89749d232d27e6da562cd3f4ad5252d2bcb8a9abeacc1d574466a37da64d64f45) (br 84 (k 5 9 0xc331c8f25a23d1f66511a2945626d29eae42ce8aff) (br 92 (br 158 (k 4 7 0x222979ac8f50c97da52d) (br 150 (k 5 15 0x4d52f4ed3f42f73610d36d51425c8534de5690d285824214d22114511) (br 136 (k 2 2 0x14524f59) (k 6 15 0x12725d7db0b22d0b1225ef37524f6d19dbad648507521491baafba511f44eeb8d1591be86b6846d666a939a745)))) (k 7 14 0x1452ea96a8ad08a2c318eaf12f6868aff15e7fc442acc713f7f9b74528a9fd4463cf4d2d088ba7f4559623692f2a8a7b9962413fced8465ba8c76e96ad28c73ff1a2f2b5cac95ccc50e671347d5f34c34a2e9ac9e8a45d274d6a223cc79e893d162359))))
(br 84
(br 92 (k 6 12 0x20ed325ca32bcc732c23ca3379b64acdb6598f3308a3a9966393e6798434e5650ef6a993147db663b0c49d4f0696668ab4cc596958ee47c5c33da6a7) (br 87 (k 3 5 0x59b6cc533cc7) (k 6 15 0x24c7f1ecbb28c8b6591e37c8b5994e43bfc6f8b34594e37ca743c4c9ca22348aba9644a73356157b54cbdcacb3948cb50d5309365cacb329dfe1354ae5288d1450967951053a44cb328d8ec3)))
(br 74
(k 7 14 0xc7244a5194ff1864f91a31d5f791b6262a29854b2ed27618b0cd48d49d0b579611fc8d49d0b438cf2c52329053c8549cde93235a66399e1fc470bb95b4c5db6cc7618c75a842d074323e2eb909db4aa289)
(br 154
(br 92
(k 5 9 0x11a5791f9994a4e4bb235868bb6c45d966da7c11ec32448533da6c7)
(br 68
(k 5 10 0x693136d08755cc41145d636b208b59cca74ff4a467cb45996a252db15e9f2cd172d6b339)
(br 148
(k 6 9 0xcb2268f8d395a1665b1c34ccb24d6a6f8dd0de46b2d86b32269994f5794552c8996628ceb395eccb61b6c4cdfe899133495e9f)
(br 156 (k 7 14 0x104150b4751fe48944b12265388f31d432cd8631d5e50d3330b4f29dfe6906930a86a512b348b5b3907bc869628ff275662ce86190ff654a52568994262b6d1718ac713a62976b3348a450dfe1b659a1e261bd7316288d158631c19578a2b1d1736c5a4b495996c745c8baccd26e5a56d5996459d374d0d34cedf4639b659e05221b72b19ec750c5dacc63c5cb0a9f27ac8db45c85996c750d4a39) (br 196 (k 3 4 0xa6dd4a8e3581) (br 204 (k 4 7 0x30caf052dd545ca8c21856b59) (br 36 (k 5 7 0x3fcbd96ac32bc678c3244b52e91a1b48bdd46d93f45544d359) (br 172 (br 28 (k 4 6 0x256db2a3172c22b99667b1c47976b3) (br 12 (k 4 4 0x9f18ea51448b9665858e69) (k 7 15 0x6845798779534488912894b7533a4fb82e29c549f22ca99561465e7431f2adcb0add536ea6904ccce6920f9f33f3a5af549894a61561674d26ea9bc91456ea9ba54f49894a7f95f8d1669e96b1ff79958a58f8b353d3d93e04a7a628ba7a939bb51))) (k 4 7 0x18e6d91643bfc5edb68b9665ed8ec318eaf)))))))))
(k 8 15 0x18e95a7eb0cb4becc46d9662bcff349133fd2748b2a31d6f3fe63390ff9cb2a4e663790d349d0b9ca23592a65d539958d342db69fca42ce569f90b6da2e890ab2ec8d42db64f98eb918e6fa2e4acc71a6db1b6877f86da1d59515311a6262cd1712b939a6c70df2eda6db618c7216db5786909d34ab236cb394917449144e47234d2742e522cd17348a7a8ab2ca539288a5222163f8c73fc65c2ce4790f359528639669f8c52bd0b6d9a463836ed269565292248a9f96b310d23c912166692255922a446d8d23cab2a5e09b43a922149395451218a69a86ff27243c4c639b631da63fb0c639b6af13925289228a23c96d51569544891e452910628e672b4a94da08a9e811522528e5799c9b429124624457399)))))
(br 150
(br 78
(k 7 15 0x7facc2edfe93b14d70c7699461b665986660ba954848faa4b3152c7618614e56a53932b90c289a9092b694d5755c53d265739514e4c8c3184b529c995c8b929cd27f8b931cdf438996bd144f5524c8c72a57222c6f185b12658a5384cb6daea518e859b64d46d9c9764d64e91)
(br 70
(k 7 11 0xab3fd290d336e6636d8634cab5a932b91332adb62adbeb325250dfe939354ae264a4c3a2a62186a95c8478c2a92e54acb0b9265b69f8ff2e49959b5c4c8d730e5230cd715265a951e30ccf32c9f2cc975c86186b5c94a4899556d1)
(br 98
(br 54 (k 6 12 0x1133454a57b1c938d1899af5316a52aac0cadf29d526c8f25892a4896aff15e6b857aa4d7b68a9345a93492329) (k 7 15 0xaf164611d4ff194909a291133184a73a922b90ca48ac41c4591d461548619c97268a943653937cea588a230ad46ca525ca544e4a94a579458952cd4e2a4954c89ab2e661a463a95be295a23d0d24aa625c832aa4b50b53a8cab92545a1d0b94a52a2c8a7a5cbb37e424ccb5b89a24d))
(br 90
(br 54 (k 4 8 0x264891969aa62529af391be52b64a29a329) (br 46 (k 5 9 0x18e592541c4915993e63929365514acd4429bf21172529b2d1) (k 6 15 0x2e4a508a948a2529a2489122e50a6fdb43ca525c94a48912351125c9be6ca55390d937d66485966b9a24d02db6899a2a62265721d)))
(br 82 (k 6 15 0x1714452667b1230945b4aa49598f3915290a6416e85b1cdb999864cae4618c237a9e4ca545a572d48b49847f549320fe9737d2742db2d11a24aa9c42e422e49942db62e499365a2d7) (br 58 (k 5 9 0x36e66459beb329ccb35ca2a526ba6214e99ca489489b212954966c30c33330293a657295) (br 54 (k 4 8 0x37ca7344d7061289624ca6248a54cb) (br 50 (k 5 9 0x29c8f32cd70a9699b665b44549224484b97630944bca65723446ba0e8fae491949b295) (br 46 (k 6 10 0xcb35c63ae46591229d72a9053a65724f98ed11a24d4f42a4d114529444909a2995c84cae4d94a5fe2cd8e95) (br 38 (k 5 8 0x132a79bf210972dc1d5c9224fb4453c2250a3097693a657295) (k 7 15 0x57aa436e664c863cccdf598cf5382d689ae19ea7344d70e8a7ae4894e79a29cd73467a690d2488b329c313445a9e9449eac41a279124590f4912e4a212b3090a5d912b94ca54989222666faccd132cd716945344d70f463cc46ca452a45)))))))))))
(br 158
(br 92 (br 156 (k 6 13 0x13144c16b7721cc3ac95954e8a89cad2f257272665a90bd51aa5ab0bad32a10a21444521a5293094ea9) (br 192 (br 70 (k 5 10 0x32d4f30c9934411d5535da25492a670d1aba5ea6e1468b3c689664fa16b5) (k 7 15 0x5a9663c9aa4c8ea68b4d0b256b7079528ca3a92aa9052a15a2c28539a2851d459a16b59a93f252d349c5acd52a45ca734495295525d19e2b288a525d24e994a9276a8599750b5a834548eacc9a2264673452a6ab0a34c7f49d0b5a8b335d3153ccb2d47a1d14247b4a53ca7174d14291730cd14a9aa2d)) (k 7 13 0x161444a5976b7a4e4bc954edc445e4f592e329127cc9992e964b8a6294aa499a5e94b449f9b64c571614b8a54b892a5498450d4db8b0a234a5548a62e2a4b3266db31d8645cdb31e9e2cca953893a8f4330e8ba4f6110b2f68da449f7a4e96a1a3bd12a85276d24bd27257623332b4d74a4bf1ad9))) (br 107 (k 4 12 0xb0a748f3553993a5f17253354fcdb252d1) (br 82 (k 7 13 0xcb284db0bb8b9b76f1356592a25eab68df444da25392b6114ea7a2753045a3ca936d964a94e2a49968d144bd136892a508d12554e5705c68b17584ab36d356592a539942dd0b50a9e0e26d34447aa53565b1c1531736d2b50d351ac54a65969d) (br 87 (k 5 9 0x36ca2a3c68ca4a5946859b634626a7b1c3652a16ab328cdb68b546a9a2ab) (k 8 15 0x63accdd12bacb45350ca3446fa552b478d1256b3639562566896e5889524c6d59a3c47ca46891659aad1a1b4a924e4ca7294e548baa694a564cd64b0b52acad234a52b88b329d524a52b454e863acc9ab2d6ac310a6a893cd5534acc3ac8b323d555cca9a57592a6aca87a93029ce54a8ad247a876d20953a2899cad35989352569336c549b6639a2c32a86ccd49ad4d2b344be36c4ea526ccd46d95263996539a22c4d16eb0cd313)))))
(br 110
(br 97 (k 7 15 0x36529224255fe515394e9815153994cac9daa6a189d95c8447c5c11283a569722e6a468972656e16e9d5d9314a4b75192b57b6c95899b0f2b4e91eb325e9a88d2668a29dfe8888d26652d115e4992e4c93a25f2b5094624e9ccad6ec7) (k 7 14 0x2ccdf2ec4acc75994645cb35d863a57594e49998a44519666f8a32ccdf264d148c4c1173465689b544ccd195a2645b1c8f59889cd53f4854625298c4c6b4acb36d899a2e53b54574a576af18e5796e34489a62a1ccc50cb7999a32b5994644d2b2cdb61436f91653cd422ca7a7ad72b132db34596ff286499466585094657d3c9945db68984ec5d66d7))
(br 78
(br 166
(br 136 (k 4 7 0x8fae4c34d5393fc7f9724894ab1ab32b) (br 144 (k 6 9 0x35ca94c8972a51653d3c29d727fdacaca7653e8a4392250ca2a4ca352c5c2a539448a94e69e25c95134bb52e56c3) (k 7 15 0xb91feb7d64acb62c4b64bab6379584b0d449a861a9eb929e2e962a94a9712549926869544a508d1d4a5b88a234ac2b926450d619aace9fa2e34e560c892349335932d14555799a86b23ca730a54a84b31592943b9d1345ca264cb16562b2a294b2b555338b91335d3b5165f39)))
(br 206
(br 162 (k 6 10 0x8fc853f4d42e4774fe424864e4a8a1a27592c469227399ad842a5299a94b90c1c29d864394a244a5269292a52b2b) (br 144 (br 149 (k 2 2 0x2f359) (br 131 (k 0 0 0x0) (k 6 15 0x9d90e489af4347c2869fa653b1146f2d4a75c8a71bcb52548b36dae2af3b5553952cc592b43618c361d6b48859d0c5f611439d9b6264d758d3b659fe77))) (br 148 (br 186 (k 4 6 0x2675336d2b4fc89a16a5a665665735) (k 6 15 0x955c4a931d2b4fc2cebcac2b33166a4ecff6da7e32d8e959350acd566a894ad69e0935d6979cc95339)) (k 6 10 0x4acacb136117244dd41aea1c5cc793985133c2d6575958b3a87171aebfa27274ac89b12c59a9074ad53392b311))))
(br 214
(br 190 (k 6 15 0x166c289b395a5214a4185698fe549a6724e4a72d575948695c642485114e45a48429cd3393a932b90a924672b8a53a90b72a672b89434ae42a52a229cd73297353d07546aa2e52b45) (k 6 11 0x30cd7134c5252a1aaa615212a6728889c9b2468a35530b759aae46167288a52b0ea42e4592a6724e4b95d66a88a942966fe64a94e52932889a5e83ce5115855124329aa92b45))
(br 222
(br 190 (br 74 (k 3 6 0x5657144535354b1) (k 7 15 0x2f3394a5212764857944571b9aeed7ab62ce6bce5514870a45cb929cd7a78d8952b95649935512294d783d5430ca948517265724191230d1e6c8d95391736dae6501672735cd3852a672b886455134b1288ce66a5a57526652c5)) (k 6 11 0x5c57528aa8c8529322daaa2accd48fa2294852972acce5519a94390d54545599a92b908b96a653850a52ea5aae66a88b14ac8a26a96295))
(br 230
(k 7 14 0x2577d342e2b1245d2735eb2488c744cdbcae146d7041ff7d5cb52a91ae61ac67f85dd6539c284ab0a83d857156551be8d34fcdbaac8441e421599ce14955571b292a22a673112e290a7e4fe9e83ac22aa35a3eb923ca7242a135cca2a571da861b425460e9fc84619966b9426d097e357294dc49a166a90de61a2e42d6a3aae52b45)
(br 190 (br 162 (k 6 11 0x2e5671966b2228350c8f29cd70316e5111d5722e4ff2cd52951722e52a4d22e6da42bbae683a9f55) (br 144 (k 5 9 0xca4ab5c9da16cb2975559caa8ca2ab274ef42b4d0d0727294ab32b) (k 7 15 0xbcab241eaa1aeb3a9f170c75c94aaccac45cc395b6f0a1ae62aa285e14da17252cad2f22e598a595c9cff54ce428e6929e6b8692c626889275de2e97d54322cab4a69685115cde672b885c8b945d114beab395c71a6149109c9a571c2952a541ea24e4893646c96361bacd459e7254ae24e559172cca45a995aea34a51d57cace66b29))) (br 162 (k 6 13 0x31ca95c84cae4ee38854ae50647863b0c872e5425389aa16db6b994a9a2e9fa43552521fcd3175722c55295) (br 136 (k 2 3 0xaaae559) (br 148 (k 6 12 0x859a49c9be486aab0a24b0a9e4849ccd6aab91c4b88da4d0db2a57265061ae6d29aa5426aa9b3339486aab0aeb952eab092ba9) (br 154 (k 7 15 0x32cff35c51097d55859c831ccaaace6b211b5990ae21865399430b16eab91756e571628b4b8aea20f5525465644b5ac954b10afde672dcb12b88df19591ac883d66aa1858a6911347e9e564693bb2e2a4b983e5434234ce4ca6cb12b8aa2ac87fb2ca7314ee2a60e56656a5) (k 5 11 0x11754c1a685d646d315c5c29532b4bc3fcca62895af3592970a52d434beab21)))))))))))
(br 70
(br 166
(br 107 (k 3 6 0xa2a6b1744c6ac7d2f) (k 8 15 0xb92561864cb6d726b1c445c995c94a7f9dc265b69599e6a854b6cd530c995cc4c3b9aa36c9f2a572831aa2a572890d912457a24996d93e1219ca9642b6c9f5c8b954a3c549b234cbb1525092ec345c995ca540ff95a3e532666645a2e619454e517485aa44c916facc1968a5162612b4d68b3345c54966c32657230d13296c2152c2cad2f257211bea8cd5fecb08b932b9172439ff311a71a3555312f484df6cbfcdac5))
(br 206
(k 7 15 0x1554a45ce6a6da7e95ac2584aba232968d14ccb6428b2968a2298da42d5862ba624895e6668a276d130cb55c93b4fe524adff211a166581364ff9a9455862e061b44f24c9534595ad24d52b8893f2666a9be88d15819491751535606624c494a2e95cd44c5175c912a99c83485aab14368a2e619439dae45ccc483abc95bfe438d)
(br 214
(k 7 14 0x1395c450d2f90a668fd555144434572d4aab29253311721a2b9aa92152b02988ff4c6a3350a9d4aaa25c612ec7937caaaa73255652555619cd144c4a94e68b652a6a38a7a869fc8569606c2486aa4bcffa8a2227f695447fc866222297ac38106d348a294c866a2cc345522a4f39915226ee4c38b5b5a9edcae497a23292569fda68b6d)
(br 222 (k 7 15 0xdcab385485112de7fcc468aab290ffacb32c4a2294a6256642605592d6b9e5672565994a6e254ea3352729092998d94688cf971b599f791a36516e85a6b59544ca17471284ac8c5654a9432dd51aad1411397ad2b3b44db15234572b4cae8a1532b28a97a76d1949711864caa66211f284d76c8f2cc8d12d57294e0494d166a1875326aa7ae495bfc4c9525cb534520e97ca6436d) (br 198 (br 162 (k 7 15 0x1529c932db33cd529e36ca99c93e5a8b545d9e255aab907952a261868baa46b27cdb5c9fecb1be5aaa22e4af484452549a3fcdf5d962b31399ab5c2e4652c3b5556b235c4b90ab9266f227d65548dfcca5212e42ae4ff30ca521899a52972be94d2c8537c9a44cae2a465ca4c24a59ed1) (br 152 (k 5 9 0x32b0ca52bcd7152b89074be425a94fc0a72b926a90bfd29) (br 148 (k 5 9 0x4cca5a72c317243d3c9a935685865bcec173399a9a31324295a7eff2bcd7) (br 136 (k 3 7 0x15135d695955556539) (k 7 15 0x4bd8122e97dbc4bf02ab66497d4cff26a13bb6a6aaab45172657253d5e2c26faa73b50d654bd55332a9cd4b29079aaaaab6192f555357fc84579867f897aacff9ad44172529ff8595a269796f2b32b4bd179a8b329497a2eb9548c3166ff2964339))))) (br 162 (k 7 15 0x186d132cd71a232e42990777f91e68966a91b64cd3e30d525e58158571688a230d33344d24853236e22604699a8d14cc9f265114d468ad73226ab336c53d86a9dcae4659ae346ae344b3bf9336e65e88ca4549114a5a369) (k 7 13 0x15114a48986578af30c65b08c3a992b2b33b4fd694bd315557232d4f4adff214441a26b9b468a16d2159b0a3f3b4fe43291296250a4a4b9c08c4a1494e04aa16bbca53812256a2e4d72d43d1546b9b5b21e4d92d7622525ae046bb673335)))))))
(br 54
(br 190 (k 6 14 0x1455453137d2962559364892642d535659ae515a2a52cad2a62262a954ca5b4aa2c526226569a2b541847920c8b265966b8b331cd74a9132ccd76a8c0a22a936569089b1d4a2ad6254ce58b4d) (br 198 (k 7 15 0x22d96152cb479064c94e6ba946c9454c6f2514c2950b4a96269895e6b91148454cc5fec5354164d1348890e4694c55e6b82929cd73454a2cc9f31cd15a8605523c9ae5296b3559569545112d25acc58a515ab6d) (br 214 (k 7 13 0x912946922657986ab0a95292aff31cd518a5e52a4e4c56acc419673450329a2ff44caf549ae488693449914268a44af0ca68a1cd742888b6469264a928a88b454a1af29166629af315344cd15aa11294cd551264a55156b6d) (br 166 (k 7 12 0x6919487244af35ca998f551348993224c9922d961a4991524cb2d1e4189f539aea50d72cd1e23ea64acd9485fe544d95a58e951aea9889a94af559394c4af63898a22d2a42a91b669b65697fb147fa265998a42cdb44daed5) (br 106 (k 4 4 0x6bca495ae3310db68ae345) (k 7 15 0x27cc718e988d1a2d2c9898e948f46b9a327186df1fe57887244af598db6889126542659ae8526263a221aed99a84453399a2952a508735c79294911a42bca5c0aa66a88acab4aa214ea99886fa844395e68a42a92d652c5))))))
(br 30 (k 5 9 0x9517254888ad2b926a89b1d2a5d12aa894e65a869a89554a9490a72d5) (br 38 (k 7 11 0x12b0b9428ea3294b454bcac8a56a68b311a6628ee458d732e2e25c85a7862a94ff6f987211724e4b91552258921445391654a172529ff755e4ea08b39485ab85055216428889f53c5ba16a8de453d726bda495d668a95) (br 98 (k 6 10 0x14b1335d31172b098e899fe6b8ff9883424d722e6424aac2272b9c298e55036e66a129d724e54a4ca4375) (k 7 15 0x2e4d7052a50b942ac22e573c691290d540518e5a68a2247fc85615146d95c4d5664cae4c7428852cdb4d89322c8ff36ccb35cb931d0a650b92250aaa8622c8ca751fe1433345ca75c8b6ae5551947152aa45c98e128c72a8b254e144c952514850b38b9354c4d9998e44ce8a98a43591451110ba2a22c6a42995c828cd51148495d15fe2e4c33fc2e66b132cd8e95)))))))))))
(br 110
(br 97
(br 99
(k 7 15 0xcae24275b244dc42aae28ba62390db22c7b478be52cd61ac7ba1a564d5238f849a54ad59b24228aa328a49126ca429ccd52d5541566a318795bd34ea6929ab0a5e2728fb6d2b52d3149cea1668fa57355152734ca418cba2cc95155920ab352dc6534c44938db2672b5ba3299)
(br 127
(k 6 15 0x5b1ec6ba2c2fe339425796e8b358a66594f2b15a8c91665927116df25e56b304a5b9534919c9d45d444b19a8a33f935469398cb6c57d71445299a88d2668ad1)
(br 148
(br 90 (k 3 4 0x12b48517132b3) (br 74 (k 6 11 0x2252349cb2aaa14ea5a5636e066a49e5a595274be8b9f0c2594894ad2e5d9192253bb911141c8fc0969aca8b85) (br 50 (k 5 12 0x1314bac4af2b49d9a8accd6724d4b746499a2b6d170991a68ad1) (br 162 (k 4 9 0xc9135466568ba42689b64513557d196d9a255) (k 7 15 0x3445bacd171392ed6edb1074eb4a52caa6896636867efeb3a42939468891b6d022cd29d228fa469a3599c8518a6e15421d44956b6d172cf0236cb33465b3511a9684d54d6da57814e4b33446d4b4eb65)))))
(br 78
(br 104 (k 3 7 0x1892b5714448d51499) (k 7 15 0x2b3352d49dd149a89c9b28ccd54d3a91a2d53288accaca9a469932113365a566b96643c5c4f4890ea1fc4764913752b3514b4b6b7aacce66a2c5111d499aa8b10b34d32499a2b6ca4a429ead2968598c8654aa2085a3ecd5194f52d0bb23917a7d159224ec9464a2165193648932622165695552d36519244ea95))
(br 43
(k 6 13 0x2c511324648bb459aa54458d2648db212e225d3952d452725dc6562288ba10f3556545348254e23fa328f64a22db0ad9aa22d1)
(br 71
(br 104
(k 4 8 0x599b229caf2b57d54ceb3526b11)
(br 109 (br 162 (k 3 4 0x2c46926452c468d) (br 176 (k 3 7 0x4895b355549923495) (br 190 (k 4 9 0xa38b12dcb32b6df35255652eb55) (br 197 (k 3 4 0xff6f52c97) (br 204 (k 4 5 0x22f352556526a4c91b55) (br 211 (k 2 3 0x16525555) (k 6 15 0x2962c4b706b2248b16892a12cc2794645ab436a36de6f46d695214e52ddacd44d6de9c92ea5d944ba96950922276b55))))))) (k 5 9 0x107464c90ea468a9af73b1ec58a228b9aa5445c5c9d99622ccb8c88b568a6b3)))
(k 5 9 0x2924d592469329545c28c9525d62349924cb6cd1)))))))
(br 127
(br 109 (k 6 12 0x1314b55525e2cee647ab65d4d54bd398987b19e573314258952518a6d15755952d5549a25acb44d2bc28a9a8d3c22e26998cb51dac13ab323d4f32e6ab2aaad1) (br 101 (k 6 10 0x6f96ab328a2a98a42aa42cc8b27dbe1469fa796b3506fa9e49c4d3e44d162b6df2d5672b0ea8892f28d32c71355551a88932d1) (k 7 15 0x4b853458f668a9cb731c539165b9a28f35c53545999333d9162b66bcce764bc531624aab256f7edf2d4d127294ada5666a9692d58cce561a3670d64e94f5909eb185acc4f85b6395216ebf96ac72a49f2bd2f9584ccb59acec6fc9f61dbe99cad664ac6fa665aacd1615a8c93395accf614399a8f3568c4c2d4a72a66a9f93e63899aa65bd7f54e273b598a753e16a3)))
(br 107 (br 89 (k 5 8 0x19c4d2d4246668b94e5aa745a9214d5852989accd179e93345c998c8eed5) (k 8 15 0x62b2c8b28c58aec85996176659956d246662eccb5396a12b0b28cbb32d1735099aa4a75d8bb8591689d4c14ca75d92645929275973f024d9651a9d626492a3b820e9ebcc2ca332d134596b211335d91e5792691899041ac4794797649aa48b65c5c276e6b092d83a321768308f98a2c51a46292169daa6918dc9191442d534594c604699aa62b2a5aa29844ea8a5152d4e652991aab9975555452a92e44519292a5c853f48c91cb73e4b49a7da791f4b5312628b1aa99b592946408d1ea2932265aa1f4994edb4565454c51e2b94d4d5aa3927a98a724ea5253575275399a929264c9a2a5a6511e4ea466648c949aaa2abc4794245b2e2edb)) (br 87 (br 93 (k 5 8 0x1062544ac5d668394ed515c53e5659a2e3254f29) (br 109 (k 7 15 0xc7354854e5210a925d399993210aaa91253266a3ab71358c9ac8c3ea2e4ca4c9ca96a3a7a3c184b5a669da2c99346265f0999c93334499428d14b9ac6a98e4ccd72b089a5733345176a889ccd173451eb3) (k 7 14 0x4596b2118f2b0ce2696a1394be673b4c4a6cad136a84bc9599a26d5a28d5255131d8d109949c8ba5a7a9792b3348c45c4d8e4cc7b22d3b4848716a4ca431347acc9c92931d39918b39384f98f355c44596a5ae4f2113d6ab4626a3))) (br 137 (br 72 (k 5 8 0x37cb514621d8e75234990a150d8e4c9626d946d5) (k 8 15 0x2b4973449337ca32cc132b72d58e12eb72a4b124db631ca92c4b5659212a4cb31d46465332d499cacd1599f45986dadccb2c463a8cb0a3299a5668accb53e9046f84e91eb312edb166a31b668b2c5c4871d5aa64b1cfa4b1a26f8655f43d8cb614ad390a36a8db588b364d14598eaac9aa2a5936d1937516e54962659466fad62b3352a5295a53999d3446963553e954688d554d192672b345662cdb6438876393e5f1be5984b932b72c45b95258b6c25d5250b2c634ee4ce5668accfa69)) (k 7 15 0x28c99a78b156a3c88b122b4d2ac932c72d2348a39c932d50b1234994448f31cada228f91795a1d66085a3d0eb391842d2b43accfa5b92b47c4facc57355295d843acc91d6d4f47d0b2ed4611747ac44d5554b5623da748d2651131d9727))))))
(br 106
(br 158
(br 107 (k 7 13 0x68a2eb312e831174fd350d63c90f6d29d673327e4aa6ac393f99a2f2313359a4c8ba7e2554f4ce9622f239d916a326aa788b2562e22c98c5e42bb095a9a429a9264d6671307f4b913b789d9ca964649ca46a593585a79393470e44c68a6b6d1a29a8e419d85c0a726599899a76a7e244d5394654659dcc9acc62edb) (br 92 (k 7 14 0x4ac8b91750c6fadd272c8caad4df2471790830a9c6f05599a427d06125cbadf31b171565192e498f23ead45aaa28d9aacc2dcb290879284899a92144c1d4d51a9f155268ce2ea4db8aa21d4a5c291353d179086153d171f66adb2569a85d11d233e8c211ab342cbb19e5db4dbe257334c93f36e9e5154f8ba544ad4b49d3b59a9e9184c94eb38988329cb385844acc9ac4ca751846acd134adb6d1) (br 82 (k 6 10 0x4cd1727d2330aa8b6d0b1566da562324ce2d4389b44859a2952ec9193350d2320cd18592689895a2e8b34556a7) (br 87 (br 83 (k 3 6 0x12b16251c5d21254d1) (k 6 15 0x19590a6a4fd2b2346ccd666485321b685ab6a1a579717d678bacd0726a90a9e830a344db6469214d46cc5d668f27e9a8ca95a2ea7a540f566478b344d0b428795a92ad1)) (k 6 14 0x4aca342c5f4c98ba6a4d666b33446d93395b0a4ac9f36c6066693a966faccd99a8df53e4205d11cfadf0fa6dd3d2a166458bf3527c3ec852b5384c9b6559f45195643d0da24acdf53ca7344d313)))))
(br 166
(br 83 (k 8 14 0x9892f2b9a858dd4328ee8590a2c5d94669a540a258c6672918df45e424488bc8535226e20c5234aacc5c94a24517224b128d1624cd34a891aec83122ab226d34f8513246fa2f190c94492a58e144c92b51599b44c66a4c52a8b9661a658a7e9f117172329fa8e6ca2e98a54184b945cdf8c99fb4accda2d131165695c4fa465294c52a9f8a334c177191dcd33ea2e4222cd72562e2c4952ca4646d9c877919f5663d17651842c86261464aa42ff59a2e6b94a9d) (br 107 (k 6 14 0x4d5394ed3147d23a7897a27354a5319997b5c532db0db99897b6d3345cfc1267d14c996d8db519531773b58ca345c842a69fa256199acc518bb4e54b3d8db22c8f27898aec8b23c2ee6aa1a8d2317) (br 89 (k 6 15 0x4c57105c9feb1cad554bd1f50d139a92b5855b25745257139489ccae63331125dc5ba8e9aced632b294a5e9ac4d721735598895a5f3507d9ac65310bb95c85fedf097a292b2be6317) (br 92 (br 139 (k 3 4 0x97a972b1468f) (br 79 (k 5 10 0x1bc2ee3262a642325ba6b134cc836d976df0836da4636e265d9268d) (k 7 15 0x8ca66a2a52bb44cd309cd3d6b37f5ac789cd3d6b37ecebdb6c5929e8982c8db2b54e67850a7b6eeaa2dc42569561571165063ba673f0bb176db4ad393e91a12b5b91e55b6c6d6f8a325445164559466d99cd46989cd3db644c8fb6f2a29e2865657b6cde4e70e16e89b6dbf21))) (br 74 (k 5 9 0x44d5e52c649911931d4a57b652911b3114a4ac7747ca7a568cc4cfa294af468872453aa1) (k 7 15 0x9989348ceea514348d4b3b176ff2bc6997c1b64593ea59592b9d92b48ca32ed5e831326f9191c45f2ad166984fa94b70faab6d8093a7a666fb1c6fade99b6cfa1272b4653b352566d93e35a3168a95ce51642a9624dbf2150c4c295429d836d339a8df90a86262953f1f057cd5216d93e2bd133fc595c49a4e852b6c932acd3242b88791a5299ab0a29633133fcaf62a3c26646cd62689))))))
(br 154
(br 78
(k 8 14 0x4e4d94a427f3a888d7648d29c9995e653450d989933345fe5adaf5922e364514658a539a2a51fe489273feeacc9191a4c94a68aa89b2052449a246ce5454645392a59b64c9beef489aa27f9ae365225d4c5348bad64fa544d9528b5323191a4c94a68a3246ca443496264a9545beeb4acae66c8aa3484bb13596b8b9a0e7d0fac292a62b5e8a1a29dabe2d6e35923234a72b8d15fe1a4d93254b8d19244ca38c8db1b73b2ad5f147899ae6dca672464b5324649446324eab22693ca6ea2cdb36d)
(br 182
(br 70 (k 7 12 0x4e546d12cc459be68a146f916599b4225662cdaeb510a5aec49c9be3e9664596b990fa4596a599a22e4d736cd1116b39ce344ccdf1bc8b6d96a324c52e4b54f89f1b689b7d792d5664e52968d146f9423b8de4596ad9) (br 46 (k 6 12 0x19d9f999be1ec935aacc46529ba90a2a929a2b6c2326bd3abe948ae6791262b1c63556d10d728ca58c8a2488f235d6a6d) (k 8 15 0x13e51a9c51ae4d70df5c9aedb1be5a8b544acc59b1c554c967c44a8a9ca473304214e872ac7b28ad4df5995f2cc8315ccf2248f252c563889aaca318ab3688d744d311546e50e288c64c55694dd42aeea2aec4144632ad29bab7a37cab99322144632ad29bae3467d6ba7acb456d9f45c9466d9ae638895984e57b48e66084559456a6facc55966d115694abe6791222566c7055c6529ba8be9934f6468adb3e8744cd451a6b537d662ad2937cb9a8e8503435b6b8d18b456d86b15cb533cb32248f3158e515a21f4df2d4898b94f946a735cc51199993349da35aaf26facc62b1cda2d)))
(br 54 (k 6 12 0x2267f95eb3254466ee83a46d70b39cb1428db65992ab914a85a26679a65595e0ab52b7c291bc9591f175c91712a45a8dae35c34ab2611bc6bc5c8b1272ad72df5985cb1ab335d6a8d) (br 46 (br 70 (br 198 (br 127 (k 3 5 0x21c62a665118d5f) (k 6 15 0x16a7d1546916a29697a265aacd21254d145f1e2b9b2b928aac9724a8b968a9452acaac89545e8ad7)) (k 4 9 0x2e4794e472888d3451a23e954b5)) (k 5 8 0x175154b528a939fe98c444396a8b8849c9123cac4baa8a69)) (br 190 (br 30 (k 4 8 0x914c4b08b1085118caf2988b335d927d) (k 7 15 0x2e41a4795c94b8d1228c8d15c8d2648c29a4d118673451a259954b52725cac22d6aa5149ca637527298aaabcb1a2a916221739918d3945d7910852c65552d4891e5625545c8f3751919cd14d25ed4f2d5c95e46d9a289b8899af28baccd7649f42e539a289caccd12e56a5c539172bca72b5193452728cdd4fa1d)) (k 6 13 0x1591733ed14551a44b96a2437717669a1d6312b13c78ae255b2b90292d5722ad422e5a2a51722d566af25e6d94619626d7226a1a5655d439d94344ebeff))))))
(br 78 (k 7 12 0x27f2102e96b21acd1455c9fa2ca51112fa28b8a23457f8909a48ca17456b8d15151152e34464d72b313a294a44445d954474e4a519294c94fb225ad173b7524e2ccc745c46c84d19c8599ae629a3393268a5646b9a28bd163288df44a5b69fa56515a2c2ae36d) (br 182 (k 7 15 0x1311af1936b6c18f19444db532633f09cc65114a5b691b4436e6294dc44a511b89295f571445a227297b6cc734497ae32b256a9dcd3f1b6b8a7f470d764aaa5acc4db45098a32db36aa69fae25c45ab44888d135e323453fa3a626da293436cb54fcc7369a20d72cdb69598e9f9b424652d0a2385a29741b58559919515114c498dc5856d8629726d95939465291b689d15a28d) (k 8 15 0xd12547fa27214a5110da4aa42688db4aca7c8488a52d1359211b459b44aa25f21345714a511b98951b6d14bd14344d72968b6527288a6229f39465312562eb89a244d4341cd1908c912f6d89dae2c5958c54c62e6d22e95b1aa5a542d4df45d6689a0e45d0645d1e4ac8495a26a58ded1a292718e68ce571246afa2ea392397c851122e90cc44e45d2d566b892a16ab322d07908909759153db6257318b97116ab36392b36da3453e891a2e93ce519485311b663a2e46959234624a93141cd79092b68d16cb7d))))))
(br 98
(br 150
(br 88
(k 7 14 0x34cb31269182a453891324a9acad3e8359f4ad34a63130873592ea395a37d3329cb526482126df264a73483f24e6b51cad3e91159662ff1b63fd273784aa43318584bbfe7e911964cc93266976db5c55abc23d966d8ae32c83329fea5)
(br 136
(k 5 9 0x34cab2cc37d665da540fb4f29edf2657213eb2cad4f32dfe6bb6c6da472f)
(br 148
(k 7 15 0x58549625471734d12a68df46bd946595e15e8549d3937cd62bcd7c492735caf4b8afa387d2bd5a752dac08f248a8e1047d244ea450b54b90a9387d2e5be29b133fcd7244b94c9442566a20f132be4268a3434455ab5a735e26a38ad31227cd6a395a4728e2d6da5e69)
(br 76 (k 6 14 0x1968f2acc70d7a49492c8db5485f262b9176a535d2a1455bcee3fd45a991a5c8cf4f1b36b14adf9093b51519979792576b4cd4f35e274d) (br 82 (br 178 (k 5 12 0x48c32cbb549b22892a48d1637d3ca71963ca72df1b6d1) (br 184 (k 5 9 0x3067fa6a83a573329c27db65d9962ed534bf4e37b7cd1) (br 190 (k 5 8 0x292df6c4d115237d8e688e41bf1363a5e54899a466129a474c5b78913b2adb669) (k 7 15 0x11936425cdf6d8db2ed2a688a73023c952b4a738d1be9994f0b35cd11c8b93643934443b9226859764e53b2adb6691131a51612adb42ccb2edbe538db2ada3a115631e2631e5e184472ac308d745b0e42dbf4d4c5b62ea53a6a7d6c64389)))) (br 52 (k 5 8 0x18e459523c8b33451a2e4912c2abbfcd76d8df3465f35) (br 40 (k 6 15 0x13337c48887244af2ad1a1ad471b68d5c8b21f4912e46f9a28d8ca9224519485496ccd45256d364919ae8489a4211c616d98f8902d51ab96244685b493666b7112f165893666b65) (k 7 14 0x8549484469225c8754eccf10cd49fa4244cff2165dabcd72448c8b254d1449cd61f9b246ae66a390579ae48a8a399ad944ae666f81f48d35a8e4bae4a962454ada3c91b493666b711132bcd723254a93450666a23523a111a55a62b889c8b28c95248cd5715b74245))))))))
(br 166
(br 162
(br 180 (k 4 7 0x14f2565288eb4a7a325894a88aa571) (br 140 (k 6 12 0x2ccd31a6954ec8b9fe9d8a924532265ae45d4adb15eb1028b4258de66a9daa22349aac67294933130da6851a0e47d1454a42d474ecd73fd134c91337d6321) (br 156 (k 7 12 0x14b152dc94285b4b2b2671754c45cf254d1752a224cf04294d72e889a9742294d20d2a11957d94a2264563352a68b91f53c3edb43496379605a19a8db2649a9e517e0a3453d2b69429dc899508a7a65356872321) (br 188 (k 6 11 0x2e8d256a857d144569e4b108be3c576866a11735254f21e4d28d26442f0ab68b9a976754c89db66a14f44cd2792c49915a0e8da108db44cd72e84a4aa855329) (br 148 (k 6 10 0x4d5655d454b0a4a92b52e6a44cd7a9a7e53d538be0436d2144e9e4d4a94854b6fa2fa10db148fa2357d1e52a45e43a9) (k 6 15 0x5885321285110df45ca7b8868551584ba28852144293e93b350421c853210db27cb39a9951f4394c52a2631737cda45c7d90a37724c48f92ba988ae4958ee46afa28845d2b98aa75299))))))
(br 78
(k 5 9 0x2341951952e24511493654b71059c4d1a6914b34ca4545ff11)
(br 186
(br 86 (k 4 8 0x34ce519232ff2bd3115e67ca4b1) (br 62 (k 5 7 0x525294e5911714e54bb91914457294a92511115296319) (br 22 (k 5 11 0x29dfe6b8369d4a5899895e5494e46912b11a7a84655f436d392ed4b19) (br 140 (k 2 2 0xa51beb9) (br 190 (k 3 5 0x792c4611744896229) (k 6 15 0x3aa42c4b425d1a5115c8920bb2b94a841a4a5508a40f22ea22a8ee5895b4284c2a59be88de5722492b44cd7949442e9947f87fb0a3bae772c495335e7391))))))
(br 198 (k 6 13 0xb325dbe3e8d78b98f4e66642ae47fcc48fa42a89a1545716c8d94871262552a48ab2e4c79c93912a9445c8b469a4266ff2a539a5c442bd8ea9956b1) (br 222 (k 5 9 0x1291af396c4d95447d14f5ae269d97319eb5cad4fc08c08a5b24a6424cea26d) (k 7 15 0x2b85788913c794ab918f2957389222234a15f6265891335d31a5ca455626abd2436d4b0842c4a563973731be3b8995e54cb99d9af39272272b94c4ff6da5eb3b6494ec422caf469623e9532e43a91aff2c52936c8422d1a5ad7923489a4697a3f3345cda56a2351))))))
(br 170
(k 8 15 0x2926891a8bca4a5634a9a8669c444471a2c5114a4693696a464692e539365b11135cd446d96399172a4a526cad45c8b94c73269aae465ff8d46cd41757d236525289490b3914f5caf2a49299c9b49ca52b56c46d91b992238d17294a732114f36b1a5a87acb9a2d99adb432d4a1236d9568ca954b4bc2ad4a5dc48a2546e24e5ad2e49ca2ea5272a48fbbd11b6d6c43294a3ba0f8d364d236d4b485b16642e869be8d146d165236cd348e229d)
(br 178
(br 86 (k 5 9 0x1f66a4d51a3662229d62ff1355891a911b29ca321e5193468aa5176af) (k 7 15 0xff2bca5129ba96ac692f9c9395458d468599966dac499132a50b136d2f9a8391892a68a344c94a58ad25a8992c51a2d1624c94a3451a4d1fe529ae5da28514f254ac4579ae48989529628d36df45c5a10e4451443e9766a1f58336d2f948a16462244532293354e51126490b064ad5397ca51b6d))
(br 182
(br 136 (k 5 9 0x344c6a7214465a5942c8aeb351965da5691cbc515514c4995c92b7f9aedb) (br 82 (k 6 10 0xa94849c9b21e5528b1bc4e5b64bd13639134f87954ccc24c95a0ebb438ea44e7667b7c4e93e90a9c46b22d1) (br 76 (k 2 2 0x344a9) (br 70 (k 6 13 0x12f484d1296599a23c8459e52931294ce4d9898b33465e22648a626bd25996244bdbe99ae497a6289b64439ae5cce5b61e59d4e4b936445a864335) (br 184 (k 4 7 0x755f428a90b026d3acd49d) (k 7 15 0x44c65099b6d13368fb8109ca52412728589a76988857f8d2578549e467956a110e579ae5cad4da0b29c972b5129a48f4fa7505c9425d14a925a462548a90c465bc9a22aea11966a2a48b284510a12e652d0ad4d1068a1e5234b4257ab4328b46d9a25596e4d14228b42569745aad27d3ad14e792f4e58ebb9132522e87d5a9b216a871a4af33cf2364450b91c84294ad4da2d45d3647a752766b7d))))))
(br 186
(k 7 14 0x172755c4c71a4992923692ab12944a589465392e4ea0f26bdc54a4e4579af19588cbadea3d25c96e5894a4b934cd45f4d24cae2528b0df493c44bea32a59aa741e6fa6c9423fca55f6224c88ccd53958e343fe8a34a4e988fa578755f47f95e939398986928cd40d335899494d5fe5d948d9292796442868a1a62693b1339227195284a5894e6fa8ccd562ad)
(br 190
(br 154
(br 78 (k 6 12 0x54a941b28cced4b891b3711568b995184898c3395e5476248bae4d9469a455e8a44d1accca4a2a4f11) (br 62 (k 6 12 0x16ab94a4a1aae94d242c4f28889237abbd2446ee4d2549111a5795c90755e521beb18cd144ecd741d23a58b935d23b3a4e97894b1cd12ce27391b761) (br 54 (br 70 (br 168 (k 2 3 0x954bd13) (br 108 (k 0 0 0x0) (k 6 15 0x4a549266458a3a7c952c4a56fa2e2e5295256a30d15c91294668bbd069a49795cb128ce34d0aa66de64244af5c86b5cd47a2a9339))) (k 4 8 0x348ea58d14b536448de551)) (br 46 (k 5 8 0x4654b453fc3aad422eb935cffa28ff4a47a12ab935d6a8d) (k 7 15 0xb94c43fd132bcea524639e59952a3215669966871e49512a3096668c4cd0a3288b6cb12732f46d140d13484a9ca3244e524ad151a2d0794395e10425572488821c9e4711851a2349588962b5162388af2acc6bfd294696a3d)))))
(k 5 10 0x42d4722652cb15deae4ae5e2a4d19c8d183ca48c94b94856b6cc745e62938db97c44a5))
(br 198 (k 7 14 0x1495c4d14693b1115ea88a10f3456454a1a74514966479a2a953135caf09f2cdbe34cb350d198b95363ca59989f5aae488a924668aff4681a5115ca32cca728d625490b55c8d2c4a93713e834a326c8df4cd172d5728d2953b35) (br 86 (br 154 (br 230 (k 3 3 0x5153914b51) (k 6 15 0x2d4b10d2948f24a581dc96acc952286b58f3138c86da23192c46961722bcd146d96297945c887a4e96a274b5ccd84b0b6457a2693ce45792252a2351)) (k 4 7 0x25fad1523ac44445fe89974346528d2c4a5)) (k 5 13 0x1355256958468ad2253451a46cd2551243619aa35892648ca957128b11))))))))))
(br 90
(br 158
(br 154
(br 108 (k 4 6 0x172689ae8d2942093a9894ac9) (br 144 (k 5 9 0x2349d0b3b78a5b08b3a998ec91e43e8df326db29097296e20c4a172483dc652b9) (br 168 (k 6 14 0x31d114c43693a4494252850acca527c952884ed66639a252e247241ee288ae479302b88a22ea2252d2497953abd64c9) (br 198 (k 5 9 0x324a5564c72ac4ad574bd1ab92ae83ca4aac446b95ea7a26b6a625297375) (br 204 (k 6 12 0x50d234ed1705ca92752948d15e6194ac935f02611664594a4a4b16399e30ca52bd922cdae9729e99a2f4b0956190e9888d5c94adf) (br 216 (k 5 15 0x302b681256a248d0851117431d12b10e45929458a22790ad0e45d0ae57a37021ae752366329) (br 210 (k 6 11 0xb0b24b92c2d0ca441cb13e94b491872dd9244ab2638c4962892955955957555613428d295115c863992108a27d1926d2c511172889be65a365381) (k 7 15 0xb6a62c92c2791ae898dfca94a35c89326db490fab6a63291315c5619494ab9162294a3d85923c816f776494a58a0f61a4961ac8585122ee24b1564a5166c9638c34eccfa98c4963134c4c32bca514b5955859b0d1316eaf35ca79bf6d2aea5cc4abd66520e41a68730c935995a2bcad639a224d3e7513e2cc9fc4a34a51af34d574ad1a94d657381))))))))
(k 5 11 0xdf90a56248ae9f8df63b24b116663a564a9a311276859494853f31cd13e93b1fd0b49d7329))
(br 162
(br 150 (k 6 11 0xb12569093e2b52b125662cd8ec911348593a92229918e9092a236e2528d12552f88ae489aa6ada7685ca42ad6b32d2b9a921858adc4d3342e5349) (br 86 (k 7 15 0xd0de40934a90a3aae47228b33b911e2bc89a166e5fe3e95e513a8579d7425cce54910e6191e2b95e7f892254cb3449f5cd644e626ab946a5889ce55741d1b2910e49cdf185869f8b331d5ec912a4c696c8a5f11) (k 7 14 0x9531c88992b33445c9fe2fab322cd13e8d713eb93470a06b61926b92ccd14aa3424ab29c949564b25c99256722bcac2164b91aec92870a4a85111a2ed65112c4953273a9d046ac2391444e8fa46a43715c84fae497cc9a15c692344c733cd730a83ee4b99c89999685d9c6fa73134865231d493453952853a52b331d936d)))
(br 170
(k 8 15 0x604b95c529485112c4a51226f53144af2aca924bd135e59904288ce5210ee689138d5c82bae559524926c92194a3425f891449dd6529444b19c8754a4b12964214b4b4bc515c511a88b929529444b1c6a741a289124d9468d128c9f5c98e4858d4e8d16345cdc421485590ea90944fa0c797b32c6ae521525592e89dce55794865956d127cc752db444ca325431cd165cbd2113915d895ca925d18ea59a932588689228d2c4990b327cd14851a4cae65250e232d)
(br 178
(k 7 14 0x94a5214e4592522ea7311324a52c432d4a6389caf2a49d4fa31cba948b327cc764db4950c3244af1a6ff615661f491295a26b92a8d1fe9d95e0e5869492f366da604fa988c32bc449b2ff4a51a60531888c32bd92ad1229588532cdf9093e1fe98b24994456629579688d1484a5234992c5562cc952b4d1639532433b42e532d)
(br 182
(br 154
(br 100 (k 4 8 0xa9a532127c2568717cc32bd1eb3166c7) (br 82 (k 5 9 0xcb09d3fe7228d72a49b2d1196479a232cc35cb1c9f) (br 148 (k 5 8 0x9cd9c47cd7b095337eea53d619cc4c9caae9fc846e67359) (br 46 (k 6 10 0x2969794690ae47907d244b92896755f133916e30d8e4ea5a2ca726c8f3491b22cd72248ae7f93a8d) (br 40 (k 6 15 0x5c4fa4892433d5a369222cce42bd5a969227915e6bb6451ae434d5924ccb35dfea9956a48522493a6c8aca96b327d728d) (br 34 (k 6 11 0x8d48472b907290a245f556b08ae63ce54914b25663cbd21635724ea5aa4dc4244ad1c439225b99cb1b59) (br 28 (k 6 13 0x6590455224d92e428e72ccb42c48aa449b227ca35cab43d2726c97228d3f2d139224b924c6b598da344cf2e4d94f9168d) (k 6 15 0xb905593a7559a42235a22c83a90eab3fe722ac8d6c92f28d722e58e2e490a273b33c438908728d2f1467d23702c6891cbca396979626437104108399154f25cb1a6c89359))))))))
(k 6 12 0xff2749f31c5253f5992f63a43290c927e92a9a5690df4d12424e8b3172d1486528d166949ae5ca6497a42615924cdc4a5))
(br 150
(br 148 (k 5 8 0x27f614e46166ab8ef5a912737e92b8a739508d42c915998e4fe04939119aa1634672b9) (br 136 (k 4 6 0x95a9ea1cd45196297ce453cd7b3a5f51) (br 100 (k 5 11 0x2bcd71134ed66459f4ff27ea4cc4a515c4a93e9d2164bd669894ac7) (br 76 (k 0 0 0x0) (br 154 (br 88 (k 3 4 0x31c9f254d7) (k 6 15 0x1391cb4224912c4a92ad194979568d072a48925d1662b4b8a552f4851ab90c7a488d4497258521524752884229275b89f4448f22e47246a4444ca34be723c9b2a4b3a344faa5)) (k 0 0 0x0))))))
(br 86 (k 7 14 0xe68529c8911c912ab36434da230d2a2ad3eb9061ac8ae498925c9126cbfc31c63b0caf33a28851224d9b0bfc624d91c842d0df7022accb27d171a6c75c8c0a738918eb93e8be824b954662750494e4fa60572988acce57d5255741c4392a51a26e6b636146ca42528baa2c3aca7623d1f939299888b44d3b4c489a5e3cc9cfa57b244bea2a4a6311) (br 78 (k 6 13 0x1ae9c9a26ca94b92cc444ca58e349ca5288b1a64962909f435d9258a54242b9524d93a94a12521224fa49e2264875294c9c2863b2d6224ec92c52b9d) (br 62 (br 190 (k 6 15 0x1a252a2246dc445cab445313a96252e24c94a4599a22b8caa98689d58d234a52c5563458f495e4ba8c764ae258d84a1aa6a5c84a4ba22e97210af294a225296339) (k 3 5 0x13954cab2e4ff)) (k 5 10 0x4f966b916668a24711562ccd127d7294df46884392ec32cc935c8ae7f91141e5295))))))))))
(br 104
(k 6 14 0x20aeb3505ca52411e66a8d2540d25ca528d9a974115299aaea4adf5652ca4a90a30e8a57a4f111659c9726c827e85aac8f1cd84b9dcb2a2e6fa12ebe90b19d08a4aad3b364d242e22a5)
(br 84
(br 136 (k 4 6 0xcb2627fccc8b196a712ac3) (k 7 15 0x42b9274ea1275c9d4723288a1d7420dbc88f27534cd45c9a11a51a8511ad0a546187d6266b651864395e5c8fa1731f2cc7d3a91f23c720654bc828d2548a1f4b92e8a729f4511f41db689cd4d32904e974791168a1e46190420a5e459a90a30c59a1c61cc52ac9))
(br 164 (br 148 (k 5 12 0x6d93e638c70acd41356195e3ee0545308a74ba4e75091b0c9144caf6d8da651272ed865792295) (br 100 (k 6 11 0x9392730ec3351144f98ea524e98a5421caf49e6a4aed457e6a9799f45087be8956d69aff26aa692a9d) (k 6 15 0x2bcc3247420fa638c09856d4e48961a4e579d491c4861a66539d4d33509391d7f28a8ca566ab10f2194a23fc8f58855b6c9f31f1231cd2145b2a5))) (br 154 (br 89 (k 5 8 0x1134ecbb3fc324c231e7293b0cc08fab6a8a9da4e1f626df) (br 109 (br 143 (k 4 6 0x34e9eb929aaf8a9a734f94b0c9cac313) (k 6 15 0x4705c9fe48b4ccfaf28d18e9e8f11e41e5d9d0b7a8e8fa7e2cb7a8e99a462bcff30e563fcee30d07670facb05cd3e4695c1c5be9eb1aa6b6835ead6f65d33b394554f3a2a7892e529645613eb1713)) (k 6 14 0x12252ac4a2c4c859a6658cb42d33518a7dfcc92be2697b1c23258a2264a5345618c342cbb4395e488d952823587b94a5115ca543490e1954a5c95e9f))) (k 7 13 0xc744d2f0c3245a615e52b24d946a16db1866facc30cdf6386c9728d4a4d31724894b1942c5c9877b6d94f29e7e685131b25ca9452944b1186c094ac91731195a5424ee0b2511bc8c209531d8648972d319659a3e53c2c446567f49f0a6d))))))))))
  · exact (br 110
(br 97
(k 7 15 0x50d1f41d3323b2b0af2dcb54a9265091914d3d4ad6644d3b4acee2548b24c76254af2cc82992a124cdc1ed2a4595e44d1f5996a8f13d4ad664ed2b45ca449d1f4acb559aac29645cd5055096e5596ac7)
(br 87 (k 7 14 0x4cd4320c8f2526a86adce66a194795acc4a8a1ca4ab23d063992f49855a7c4fd842ad3f373449523e6624cabb989ba5247a349359bec2ed3b99957172670716e52c6b2524fa2cfb4988d1d44d48b6aa4d6713) (br 137 (br 67 (k 4 6 0xa12c4b52a4830a96397e93) (br 72 (k 4 8 0x1967d96649ac49b8ca8d47449906d5) (br 52 (k 4 6 0x59a5c65966a12c41d54258a7ca9) (k 7 15 0x2c4c90b10cd156d162649ab311965f9671d126478b323d2e354c92a58e659f41ccd94a9424496a588932cd3e548b4398bf4989f2c49359996371f6599964f97e3556a549044496a2cd42588b322d3e5492c1424aced2b1ece652d264ad0627ca92fe161ccc77d99655095284935996a24c97589525f)))) (br 67 (k 6 10 0xca5fc2ccb4aca1832cbb435ad35559061530b4bd271d2a63191f5d9064ae862849f18c8350d9727) (br 142 (k 7 15 0x2dc8d22cbb32cab24c3c9b254acc053d6b5914535215565d14e4fb54b2354f22b242aacc71d512911454a50a9a8ea6a8468ea6ada4688aa4686a9a9aa42d6549489a45988955824cba6a8d224d64790d3492252273) (k 6 10 0x2aaa2a0ab120a691d45354585b545596665cd4598689665d559372ad05588ea1f685c157d468794e66a17e5dc2dab27))))))
(br 130
(br 142
(br 97 (k 3 6 0x11ab33fd0729495) (br 82 (k 5 8 0x26efb36d0b4ec831563ed4f639fe9bccc32d1e3ed3b36e6e29d5743) (br 127 (k 5 8 0xcb34c24e5e94a62599934c4b39bbec598ee6891e3ed4e55e6e29e9f33) (br 67 (k 4 9 0x5f56b539965fc2d2f45c9fa86a2a5307) (br 101 (k 0 0 0x0) (br 57 (k 5 10 0x2ccd324e97ad69dae629e86fb1b669c5d0714f0b) (k 6 15 0xc723cd50d52098a268b51b495314d52c8d523cc71cd644918e6a956539e5691f64191e276fb5994e5fa1683ca45a92a8908f85a764596615c8f7d8d5345b634556af0b327c492bd1a2bd0a69)))))))
(br 70
(br 147 (k 8 13 0xc31fe69129579863eccb465ff59286559297d9a685986910d12ff42686ef451165d9a6379612875323345488b3578795288f61899aa6b35fc8f276cb7fdb4ac8ba9a8de3ed0b579867f94bbd0b348a8a1292658a9121c47b0ca513354d664498a4788949596ffb6eb4b6a8a2a8d2479962ce6e2ccb513334d66ab0ff2ad6662a6e9f28522156cb42cd3438599063d8973311efb2ad0b578a591655a76b332d879d) (br 97 (k 6 12 0x2ac286a12bdb68f25447e76b32a655a533323e99cdc949572f095a1ada69a6665c1c1673753e6669a9697996ff) (br 82 (k 5 10 0x3fc650bf34a9b3913b3fca29ff6d50a9a4a85162b64a2a767faa479) (br 127 (br 101 (k 4 7 0x18a358fe5dcec53676a9d1d07) (br 105 (k 3 6 0xbb9daaa83a66b3) (k 7 15 0x13359899acc9726623abe7e4ce6efb0fb59dac8b099acdf75352c10c572c566a9a673b0b3225f650a0e479334de76a5aac4cd5647a6e8392e5495e51cb7a8ec99f69bcec92a6f3359816acd8adb17f9d8c552df62ce661128caccc59b859cce0ebb))) (k 4 9 0x47bec832fcc52cd2f45d07)))))
(br 166 (br 97 (k 0 0 0x0) (br 87 (k 4 10 0x10623ca7a1b070b2cd334bd171b6a5a66ff) (br 127 (br 101 (k 2 3 0x8551ca5) (br 83 (k 3 6 0xfe62a323687afb) (k 5 15 0x13b51c2cc9357d578c94a5baa64ed8aa5bed2f4cc5bd3c8f))) (k 5 6 0x5847da3caca734511254a722ad452ecc498a5e8ba8a87)))) (k 7 15 0x599a25a92a6aa444a5454e5f634e4e65a76ff0b341cc73fd2a65b0c354ab4a483d155e3493b18a4a9ab27515222548921499232195196292a6aa44ac95469515fe61848c9c3291e55abca78b39da966da66ff1b24c8c349d1e328db2a5567f8a9a2a942bd662cd3eb50d97fa52c5b686dd3cff1a54530c42d2f41d5e465fe11f314ed453fd4a6198b6dc695930c6924ab51666890749cab3fd4552db6fa6d))))
(br 106
(br 142
(k 7 14 0x31cb70796445111e49ad5a28b98f0b0b9c2d062fd268b14e27d724cc7745d7ebb12a6494a5b9326397e106a72d4bf16a94b4527130af27d7216ea527d8a18a49a94b92dcab5fb6c192a493248a549f538b91e58ad30b5254993e8d2214a4a5449a2e83a26995783a96e952aca70f24aa7c9716a995c853344a48b7beb2228ad25acacdb34c9ac4dfeb3)
(br 158
(k 7 14 0x59a6e47ced4334d2951c5c9a22943d2e4d15393b2bd7e93c2c17f315794e5c9a29d85cacd4333d3334cbb42e4f2b17e132b94c54549d669bc5c54d334ad0b4d5295c95e2be9f0714e5f9a22bc9aa7cb107f5091a4f916b71425b9325894aaaa62bf345b60bb3b54d4d36cb74a46ca63355988718c9957d710b73eb2aa28ab2921652a634d23335498a708b4d4b5539f49aacc53ae5a713)
(br 166
(br 38 (k 6 12 0x42d3b12a4b93e5d9a634d66b917259cc498c5c5cc9350cbf85abc5f89f11aaf6d92650d6669c4c31e2669863b6e565d93344d3b2564ad319da675134d66ff) (br 62 (k 7 15 0xe6b2b14632de5699acc5ad6647a9edb166d311e2bd314188364433a188ca2cb953c2c11a5091edb2dc7725ca7232b3345722eca752c7c9d8ee4795e59a631715e28516479262949924c8323c953458e096498ee8b20d4e29da64ad193448cce56713) (br 30 (k 6 15 0x194955399e5d9724c96255c2cb34d459b4c5cc642cd7745d722e69e33e26095358862b926b32edfe8d) (br 22 (k 6 11 0x8bae42acd127d734f5145ccbf50e16af04f95e8d6d9262e5a6514692e567130a18989334d1e0695dcacdb34d534cd1359bfd31) (br 14 (k 6 11 0x44cff5644a9663aae4a51226c94218919244a53652928892344d3450d232a146d9166292a2acaf255720ca8cc2cbb34c952ad4e24cb936cab68869154b94c5666d) (br 6 (k 6 15 0x5993eb9294a2a62af166a2c5c5c96642a9234c4c5d9a659bfc12f39a7252c7e762ceeea7a8a4895e50cd32ce2e0994897252b142bdb66999495554cf89845927134acbb0ae45acdfe8d) (k 7 11 0xc5b64a93b5989585ae4af276a19a659c5c2bdb6699664994a194ab1308b24e265d8b72ee561762315c8b59bfc36d729da8a988599324aae450cab6d9a2a58f8b35162e234511e54929452a629514a98d54699962624cb936cbb34c998c595acdfe6d)))))))
(br 174
(br 46 (k 6 11 0x5cc4c8996b592273b49cff0a1ac9633118a4a9352275930a93ca542286fac8991288b35a993451139499355) (br 62 (k 7 14 0xb945c8bc4c8995f3b3129cbfc9bb43274c44e5375981cd294dd6649629a2565390ee991a52950889a4ea1644a242d6a64d14578a77f9222cd172ecab36d722e4c90c96141c663fd3b45e6e5ac94999b6a19615ce2755) (br 30 (k 5 9 0xa39b683a2eb91665a94eff4c4899fe98cd4caa6355) (br 22 (k 6 10 0xb95e53132442cff46d645651b6524e7f89f25429194b52857298cd4252b34951a2c9a24a9135099345) (br 14 (k 5 10 0x4a5721226d1a6b28d15942c24ab236b14acafb852551b450b9565393251b2528acaa6355) (k 7 15 0x2443c8cab92d432b22be8a25acd4c95254517298d54939fec88b9628939fe89ae4ca4a91330ab92fc95a16c2a84d1734284ea4a4d9288dac52568a154915146da5683a2eb92be1c8ea43a76288d2ff3264a3fd13226a1d16aa8d18a4aab2989920af2e58a15ec52fcd12e57d2846a4aa34c9a2859abd310ca2aca7349b250ae44a91aff929453fd134c6aa0d))))))
(br 190 (br 146 (k 6 13 0x49cff0b3344d2344aa248e3451ff8d2d44ad07a28ffc696a7d2168392b2eca77f8b32fe4e41e623d14a2cca53e9340e5a15c57252922348fa6d) (br 170 (k 4 6 0x10724e98ccd4336c9aa2f13) (k 6 15 0x2cd1310eff49c3b9069591e2e5665f92b44c8f2fcb3c28d93892b68b9a49d133fca5268b94ad14585719da4e9883ba0e95a8450a548f20e8c96ab32326496aa73468a7d27693a624ad3b42e8b65))) (k 7 14 0xd2b91fec492e6cd649dab3712767fd4434992233791a5513266ad090b54c5593ed921697ac90b45d3b50d614bee22bc9794d14216b9a2aeea791f4bd2b42ca59d95e42d2b7fd9457a2e2cdfe89d54294c99d85cdc68a4ed0b4adff25))))))
(br 98
(br 146
(br 82 (k 4 6 0x2843fcdaa289b4d01fa8e6d5c89751cf28d) (k 6 15 0x7d534a68a6926ff8c8a6e859529b6528ec794f9aa8b7119d5e5a1ae8fa5a90ac788ce74a12169b595c85cd764e9ca3459531ae89a3fd1aa695eb1))
(br 142
(br 82 (k 6 13 0x44c831725cd47366aa36cfb31cff23cb9d291ab48f40eec73fd612e4f21f5892e561b48b946e344c9b2548f2550fb32d13aa91b45) (br 46 (k 6 14 0x265455bd2931c1dd320929f4692a258952a952ff046acd325d8d92dc955a94e549f47f98e870b30072dc72418929f2543ba651a09f1c92a4ca3415c8927252ac94c77aa883acd0b34ccb5a8f2b9) (br 76 (k 7 12 0xa39feb3364bb27c7f9762eccb9987f8e63e9723d7d9072fe262cccb44cbb27ca35506f51c959a699a26ff599765f83eacd0b22cbb5ba3424495bfc399f5665f9760eeff23d295390e549e4126b323c6f27c77488b31dc9517dfe16459a15724396eb5) (br 40 (k 5 8 0x2d4791f449164d912a5d95e3449f94852249b28d) (k 7 15 0xa90b91eda4d96440e6522ab72688a91e89a790f26cad429a43d65fe4789727c4fabc2cc63579e44f926520fab30210c4395996a5da5459abcdb252104492d4ea9f5c85796a7913e49a489f2d4af6ca342e47a2a96a1726ca7c45abd1a45)))))
(br 166 (br 162 (br 140 (k 5 12 0x26ae4ff28659a2e7f95e89a348995e5122e9d9fe5d13234dfe57a2675227350b789a3eb1) (br 200 (k 5 8 0x8d174a56842891ad9172992a423532d08991b54339) (br 80 (k 5 12 0x9214ea5853651a54dc446d64510bfacb6298ae26ca72991855d7524cab329) (br 40 (k 3 5 0x44d32529b28d) (k 6 15 0x4e5a92c5291b41c831b896216120872b93feb22e4b1948dca7215d39328fa2e89ab9084ff4c85c9ff594a4923fca5265b28d05c9345d215395c4d94a51a152724ca526c96229))))) (k 6 12 0xa28c9b425cb354d72b0a525786595d8f365fe8d172b6ab22e6767fa625d1726c8b93fcda2849ce447dbaa9452a62b1)) (br 174 (k 7 15 0x1190ba1fe5c8ffa4a651a50d64755c42574b2c57733d5f5fd1a34ccb3ed6a508bbe1d5f9ca0f2923210e57904579fe32a44899a615d27215666dae51a988252911c8923c9b28d2888d4c47a0f28c9728d1142c945293e89ba4e7fd6413eb946e8589143292e9392d433e27192bd3158cd43ee52244b91f451174579feb14c66b55) (k 7 12 0x14a358991c4496cd641695e3e922528a12e239685595c959545894bdff350b92be6a4c8b91e54b6508d0a4b55883fd8f67f0e3febe8d949594a43fdb29c89f2cd7294a344a45d5999658ad42e6e217371468ba54b129ce445a939c89f66b6d0ff3666ab282e91b29294ac91a588c63ab2ab899e94cd6db55)))))
(br 146
(br 82 (br 158 (k 4 6 0x1434ccb2a6b2730c83d3d45) (br 166 (k 6 13 0x2845915968465858db2accf30c1a6e661aed1a3eae40da3e9fc7529d727908f9f68d1f5723cb23a903fb992e2dd8769095a84d185aa29a96ed90ff46a6ac9) (k 7 15 0x3cd6450a8a692b3712c41fcb71c5424a91e0fe8b539967d162b48348a27f2dc713ee34ac8fa4d0bf2c6fa30c851f46510ecf07e61aec2112e61905723c959514344cbac97e3cdf4d20a12fcb1bed143d11e852d5922b26917e6d8c3208d2b91e45f96ac9d68b2ce409aa1194bf1c8d2c91e42eccf1c8f234ae71a8d))) (k 5 11 0x7d03953d72b68b9b88b9aca353d1441fec73e91a3694e5fac4c9))
(br 142 (br 74 (k 6 10 0xb95247fa2424cd35997e5ba645114e68883b0d0b3ec9f2cd725d3245d87f564cf42c7da623eaec995c8bb53828a26992e5a2a5) (br 70 (k 6 12 0x3fc7d1b2ab2aa1a4313e9f6b91c467926899867da3c104ab21d9e5db2c49976bf0b91c47d09e3c97e891564ba266b0ff2ad1293598085295c91226b594f4f26caac20a5ca568857acc59ae53eb5) (br 66 (k 5 9 0xc728a5db2ca703aaa47ac88f2b9065ae58e3694e127272ad351c5665b93eb5) (br 62 (k 5 9 0x172ab21c971b25c9d4a714e3a944c91552d5a26594ea5) (br 58 (k 6 15 0x5c94e3d5a479144598ee439264b912c397e5396e688d9264449b3895a529b684cb12b4e74619a7650c67a22459186898fe69ae45fa5299366aab5) (k 7 15 0x17359525291e5a24f94e59a4429ccb186b3489c46397e1132734d664fa64c91a2269725f94e2fca72e4511736914ec934851324b52e82896a990a2b49a5222d4692a4e22e4712fcf2a50939a6b34c94e6493e688bf29caa96ad107a3c96a4cae54a6d)))))) (k 6 15 0x554652da6d0f47d03eae4ff558972bc93598da3b8712e53e2e52a6ca34638da5392a4697eb111aa50b994b126ccf4c9)))))))
  · exact (br 97
(br 90
(br 94 (br 108 (k 3 5 0x8923c4a8faa325cab) (br 148 (k 4 5 0x1f5a92ba3e8ab592b31d) (k 5 15 0x41116ab594f51d4d42089b899386349c329c8589c47a4ba24208c749))) (k 6 11 0x1e4d92ac4e442085123c8449666cc746d1c8a25a479b89d422d121cca41228909e489dd2b41d164a52ab1))
(br 130
(k 7 15 0x544b725ea7d0c2dd5e2bd57b1a973b0b0aaf3718eb7d3d317daa62cc59cde663ed379d88f5bd4f17ab5a3b8f13d5316e55aa6d115eb3a1c9c5d98e53e4f2b29e35eaf53e868c9434cd4baf87f53cba2748f1fd1931d264ed434ce6a23c89284b3275b7172dea5a4e2d65bc9d3322e6daee86638ab274b6a635331d454669a4ccc752e5f1f2ae5bd1f53ca7db666b19962de97a9f33a98bb6da5707)
(br 162
(k 6 10 0x4a51d32448a528d18e5d27425caf5994652caf6d88d6898e5511941d162ec95abdb66898e450fb4ac97c7c8fc4d9224ec95e493c65494a562079389166c9cc35a3d1a95)
(br 154
(br 85 (k 5 10 0x4c45d2c51d0a331caf89a6e9793331e3e2a69dce52f93a0e75) (br 99 (k 5 9 0x8face4e646a1a276b2869b8ee59d2c1dc6b2253d5093a57946db) (br 78 (k 6 9 0x2526ca32489d4450fa369162965da548bac875156dac90c93eb2aac89246522b10fe938ea2a96669) (k 8 15 0x4f43651268a0e4917a4892a2f5465b9662d13991a0e28e262ccd732d3b93d842733355d636d91345996a5ed44cd13b7a7232d2e22ccb93a979915e5be66aba978b2de5be2683a4f7d12729d1f44f3e52d2721cbb536d6566a35310757aae45d0747d76a593b52d1393cdc66571a7a3e52d5749c676ae6d1a28fef55dac841d571feba96a4e751468f87557a4e550aa3aa54ab87d3d8aa8dca889a9f2715f0747c89a4e8fe7ca6e16db29))))
(br 74
(br 186 (k 6 10 0x24697b255913164d34aea7a2ecc7a694463a5a9ea9a5d13164a9a489d4a4912bd0c7648972ed131d) (br 194 (k 4 7 0x9db24a68ba46aab5906d93c7491) (br 210 (k 5 8 0x24f952b2bea5a9ecdccab1c3a91a93893a97555f55dacb5329) (br 218 (k 5 9 0x1276497b590da96c74914c551147648ba3a96249e524a63b95) (k 7 15 0x5ae865ba4f5925adec749118d31e5ea6cc4b8962ac9929395d154ae8f53d4b51d49e6e2bc7da5c575929ea3b27478589932d3135d49e523ed1d4a58e11283a5ac92c53d4ee5429ac92f4b14b53dcaa624888f31e3a24f1d94a57d51314756e4693d4752f93a33c5)))))
(br 194
(k 4 6 0x564aca3ab7253275448eab375)
(br 34 (k 6 9 0x3254d18e5da4f292e2a694349c8d94db4539425ba4e4e8bd63d642355e18e555094e3695696c7531) (br 202 (k 7 12 0x3992e93b249eaa37124ebd1126cc741cd3ade8389b2732a9510e658a3ab71e8399543d17ac7d29432dc7f2349d15341db6659f6554b8e4ad3714a6ba2d7592c2abca51d93d548e89d4b5a50f4bd91665a5c659164ec9c2c9b35daa8d4bb) (br 170 (br 26 (k 4 6 0x2fabd324938c9b6ca4469231d0d93e93b59) (br 18 (k 5 10 0x23d29274d131c0fb294b87a50d51a5a4e9c9a24a6f275) (br 10 (k 5 11 0x25264a9a8e85eb46b34329a8eab37b1b238a348e8d248a62acc9c94a3a98add51) (br 58 (k 6 15 0x28693ca448d4355d2f41c3394db4b6b42b12dac9286b6dc44e9a34d29b3129a911562247d28652b4a92527631d) (k 5 10 0x8d94db45d129b6af5712534d0ba468d95e9a35911a912524798f1d))))) (k 4 7 0x15d4bc58d35711a93ea62b6a4ec91b31d))))))))))
(br 107
(br 90
(k 6 11 0x23c97256763da7c25daa438d95eacc59a2c354b3ab8b783a870b0d90ba94a2d7a58bec225295e962cb)
(br 125
(k 7 14 0x11d17a64a3a75614651923a8db1ad7a8528651927052544b9765557aaca0a5554b64d4c23a852c3052551210a82d84a622453c28934ccbb15d2f4e69e414752f4c94b4ca9ecdc588a1a4eaf95512548894e52f2c60a24ca11f4a96291d1f4448ca9ed0d2b2909555592a696d256526289182a742b8a32bd3f1b3276497d36c4eade0b45)
(br 83 (k 6 11 0x266a1976cb27626e94af43d9665e922d54757665c8c4a59659c7ca784f89ea7a3e47a2c7fa5837d3cbdc7d5f5d87f11e4f9165dae6b3a875f53e670b) (br 139 (k 6 12 0x27ccb36cb319641c8f45ade4bccf3358d3f06f5993e5f8cb45c9c6d9fc41495225624592642d271c4c54e8bd548bd50aec11e97ccd6350db649a4611e3da86db49e2624d66af) (br 153 (br 69 (k 6 12 0x2eca332c4a6aa6293d6aa6a476ea5bc6ad1e9a2f67313161478d52cd6ec992917c7f23cd557d4fab9534f69b0b26a3a97a6ac1d1f) (br 55 (k 5 8 0x9d354bf59c2ca794f91a5e8fb6c589aa5eaec9491ecb) (k 7 15 0x10b47d0748c174bd2a897328ea62927290a128db65e966d50af53ca7c8db6419468f1b65dcdc62889b6cb32a6ae324d5328b13552225c8f44d0b20c3ba32b332d7a7d17a4a66a4e84aba87d244ca4750a2446d2f49f6a86db54b12a58a290ea4a855614651d4c52565212abb23e9192edb42daa55c652453a9b8dc12c7754d2f47db685a4e2f57625c8f1dcbd27d9645))) (br 69 (k 6 12 0xcb36ca59465dc1c8fa8e29f612a658e9f579388fa0f5358c9368cb3a58bf2ccb749f0e55d27bcc2c3a94b28d276a857b6d7b13) (br 62 (k 6 15 0x13b44d1f152508f659c9c9da6e93a0e91aec598356dabc589aaa32965d95e0ce28d67ab9b2bb52d3f2be4636e3e32e4e276bb52d2785d3c9395e5192742e9f871b69d996858b11d4bd1469bb56bb79) (k 4 7 0x13b2769ba5e55e46bb2bd27))))))))
(br 87
(br 125
(br 148 (br 166 (k 5 6 0x474a71135be14a1abe346db5515d46962c514f4699345) (br 151 (k 4 7 0x2d51295c74a58b793d549dcb4599a345) (br 156 (k 5 6 0xc52d4b6d545aaab3d085576b3050b724ca346a0b45) (k 7 15 0x931522a58a7b2aa5aa0a8f183aaa0a96a76a4a7ab716ea312744d6f4dd5f1274bd3eaa23b552d56d9e8974ee5a2368a5b4b69a25f4dbb0c7493d554582d0ca5a922b31d5b5554b6869fa8b9d0b724d6a5758a4a9615b55d82e2462ada9fa5a4fe0a14f37aa9274fc5d9274f2246394f9718e9fb44a2cae877f)))) (br 99 (k 5 7 0x13e558d305093a25498e9d449e3a8ba0a54af4939272f63a8b952c9) (br 162 (k 5 11 0xd90651a4bd8e4b0926b22ce72255b22eca754c1434a0a415531d17d8ba3aa6a76c9) (br 85 (k 5 13 0x1a22357a8ed6410b1d1f48d448d29c8b24153968952b7073575393a91d2350a4e4a982b6c93) (k 8 15 0x1635948c4148546962db05344db64750544d1641adc9310aaab248baea5854f4c60a4a8b724cb15af0caca9a8295924ca98e8b72a593b51234bd3b415b636c938b8b71c47f2a51659e9c234c98ea7a82e64469523fa4f8b2aac2a0a5a92a328959e8b724cbd68df493a622a54b49c9398a730c93992493a966295e3a1d493952a8af64618a4324ea595c629aca79da2e23a8ba0a9da244125a653468612344a571d5654f4c65e263054bd3d48e7337)))))
(br 109 (k 7 13 0xa3d3ca7a73333458b26668afc6b1a3431a2b311e555125086ada429a353d9985f913555e4a150e9e10a4b952b48d45bd331566aa29aa8d3e8b30d53d5a5a3134bc3453353e272b08525cfa9e9122247f5089aa331326663d2f3f87549a474302f48d8358ede49d3d1e27b35176a94657e464bb24d6717) (br 137 (br 81 (k 5 9 0x49c3657a2ad8e599f4278dc2de72324b7938571ac9327a2c4593e4a97ab50916aa528e912d1) (k 7 15 0x8927d792c74f4ccb53441398e5864e22d174cd1a9ecd48b89ecce6aa396a4f5a23924e2f4d523482278d6b725a0e77f256b5a96d51528baac8f14b29aae478d6c72724bccc55e543e4753545c45e546a2d48b3467a2249527c8b07325d167d46a4c24d1624c46ad293c6493cacfa2a5a22f56ab3)) (br 81 (k 6 12 0x1372f62d4d529f4d50e760d6158973b1ece617e8b2869bcee4e49d3b9c95149d4328653d3e972341cab) (br 85 (k 3 6 0x1070d14197e83cad17) (br 73 (k 3 5 0x10745c8e97695acd45) (br 145 (k 6 15 0x3145fc4b4f54b4e66a366868c98b3b0e26289e42c74a90753da96459b215cd535c9c45a2e4de668d12a2290a628ca41cbd2921ca323c88a8ba54a727daa10695a874f49e52bb) (k 6 11 0x2965fa6e25c9f4dcd72724f3b03ea6f3359a9e232b314d4f2fe2ebb13317ea7c5d768324e2cd7f20d4f0b39da6ea7c5d762ee968b25297c1c28e62b553731c50d4553e3a9daee4f2b))))))))
(br 137
(br 67
(k 7 14 0x5ab2cb311f24d5629e8faad2e478d12d4c922d3e24cc95f88fa2d674b10a09e4ba961fe7335534ea27c8f2fc31d3c6c944692a63a23cbf2549d27cb32d5aa2a49f22cb55e88b64b1c8f8fe458d56896aa32b22e9aa2ba85d66522a6a7abf613542ae9ea9ce66a2fe4645d9327)
(br 62
(br 143 (k 6 12 0xa32dcdb28a36e86c9b126aaeab5933a6d3c536aa428bdba96a892665ba4e5194d24d293258e2aca36a9b77317a28daad1) (br 63 (br 175 (k 4 8 0xcb99a4eab24c499069736c2a49799a4eb7) (k 6 15 0x11d36d191265e82a4c542c5f23d164bd2c85a2e95c9d56257275b85596f1d1d4d52f58e31c8b6ddfc0d6bd1319aa3b992456d174db558bd5b546234b12f5976f)) (k 7 13 0x49cc736c5eb2c24ca30ce4baacdb2984bb6cab31ca3328632a48d2dc933b851cd45b91a548ab55214b544896ccca349cc78c84b946ab36e0e8f036429a5ec28cccd4b2332747d7c6d8ae8c9264cc9724c9392eab36cb719655b1e9e22c22d1e2daacdb31c932df1e0ab32ce6429524a49d4bccc999574b12e22c7325d565bc9ebe5f)))
(br 52
(k 6 13 0xc718e2d92e531aa3a875354ca8b17a58becd1162549564199616e65a3cb31b663956499429f126bf29b1f4583faac9f2fc99b6c54b1cb38b8488ab449533551485156d568864a3b750eb55515f673)
(br 47
(br 57 (br 147 (k 5 10 0x2b32914f57ec2ba94554e724e48b1247942d296acd4355a25aadcc9) (br 99 (k 3 4 0x1d49f2dcc9) (br 153 (br 143 (k 1 1 0x137) (k 6 15 0x1562db4d4ed4b55d4394a6e6ad7c5596e7f1668f1b6658fe47ebc5b9616d9aa9bd3c8e9196aa6e47652bf)) (k 4 9 0x359568f91e4f9665f8ff4b)))) (k 5 9 0x779aa9b391174b214588ea5e9ab27075558b514d1e9717a224792cceac7))
(br 42
(k 5 11 0x54ccdb6530a34f92a6397a59996b51b663bec2551a3a97a6ab44638b38b9f65a9a291)
(br 37 (br 72 (k 5 11 0x45cd12d4fb2c46aa9a9aa3a5917a29124469aa8e9e42ac9f5ea3a4ea245e96319) (k 7 15 0x32cd445344fb314b513b6a97a469332c32752cc79aafa326ea31cb531485b693328cc725e9a366ab591592db354697a2fd922d5aa4114622d176a99258d1447abe3563e5fcc453d8e51855d7c4bae66cd3e671d)) (br 32 (k 6 10 0x2dc3a8b3628b5359269f057469aa254ea7f13324d166896abf296938ea9497a45d296ac7c3c83912479224b53aa3a45cb56a97a91) (br 27 (br 72 (k 4 8 0x1561e90a4bccca31623a97a6ac9c8e97ac7) (k 6 15 0x4d4fb314b518a49c4eccc64b1e6ac6b0abeaea18f35b693331c97a68d9aad64519164a4d53264e63d143bafeafa3e2d57e95cc49998f1d)) (br 22 (k 7 13 0x891391587b331aa8e97ac70d13ee7244a8c6aa6aa2c9c5f855a7c67c674fa9eb711a9eafc46ad27dc7e662d4fb3f8b51165a9a3535a4459a33d3ed8e166b517ad1518b09aa565539cb2a48a633516264d146aa52a2cf64e73) (br 72 (k 6 15 0x9dac451175168b8525a91968cd43292a7d96b590d11c8923ca345a83aad51224a32bd0b28b9a25a955b4852248f2d50f21d5131d) (k 7 11 0x25c6a9625ecd45e8a258d746cd542d5176a88b2d4a35894f3ed93450588147db268b6d0a32dc93478a3bfabe1ac54b14689d53e4a4a9224d93f8d95fc745fa3ebc91d4ee662fc458b955515f63656b31)))))))))))
(br 142
(br 72
(k 7 14 0x5392643974519b691b548591a93b9a1544f94ed1216b26907d2d6b216ad51345123475cc9e4a381d45dc48aad525555514921f4d12d6b22d451a4ed52c853b54d3490b53aa0a5e872a48952d505ac9754b54d5a46890b59524d289)
(br 57 (k 7 13 0xbb93b2d0709f4fd664797353996838a732c8fa7c2ca7a4e83cac8bb6c2ecdb9b98f2316e4a929499562d5352557a228ab2f4a21bc5d1ec932dd92124591e4c96a82aa9294a2451164d93a9292543c992549b3450bb3668a62e351a7d) (br 52 (k 5 9 0x2468b1b665c5cd129c22447a148d55847a148d598a2914d51d54211c7f25d4e2ed527d) (br 47 (k 6 10 0x20c932cc4798ecb11663b6cbb1f625cb3a58d59f8559aa9752ca999857e66fb4ac68c2d8e11e54acccb0d6ab93899ca4ab355767d) (br 42 (k 6 10 0xfe57166519f43fa4ebe90e8f08f43893611469391f4510e938ff370751156e289265e992344b345cb543b1c25d666d946d5) (br 37 (k 6 10 0x4798f0b2ac4798ecb36cbb48c939a51d4c50f2b59484923e8a3eccb638db28d272edaa22e839fc3f23d567d) (br 32 (k 6 10 0x949164de4e3f95c51b1cbfa4e51b542347e29cfeab049aacd531e162acc7659176d92741e5631e4687) (br 27 (k 6 9 0x1d4999764de4e3f95c51a4e5db5432e9eafa7e97b1c49cfeab0d5126ab31e166da7649cc795a4687) (k 8 15 0x29ca331cbb2ac7d9464ad665d9961fc8f55c9c5a98a325aa3468a9acec1acbb93ac6838a90b36a98e5d18e3911e6f0d1b694e938590b9d84bb448b4dd3b15659c5db62ed2741e561a25ab1c8f91a1c18f4fa5864d2c7a4b8c52f5524a4d52ac7f5d89728cbb9d8a32cccb2ecab9385186f4598e5da4f0b176cb22e9da16db2165dcad234388c53c7fa5976548a32a4ab938a32ee7622cc720e65a5e91a8c518f4659572718aa92ed0e2d)))))))))
(br 147 (br 62 (k 5 8 0x5992ab11ec750b144a32bd354174c9658cb2ccbb9189aa8acb2cd1f85a5687) (br 57 (k 7 15 0x45c275a25a916cb19647a9e8fc2c129324b15f8ee8b45d766394685c8cac8d1829932b046a1759aeaaa3448fb424b5f4ca9a25d176859be0a2eca342daa2c47523589356461aa690de49162cc9e4890b347e66a7996a9a47399aa44b7) (br 52 (k 6 11 0x1665d12d47559630520a428eabd08b1bcd1ac8d1c48bb449239ccd45db543f94353d76167234589aaaca9688de87) (k 7 15 0x45935a59292d517a1992cb2aebe94f576d69e91fa2a630b26abaafab6a7aaa8c920a63231a25acac0f35951d3e3156d554a3c15621952cd56439a3052e9051e57d468ea16a4ad64490895596663c15195e8589e43aa2465a47399a8bf28c999168baecab6aa444ee469595720e1622e87325967d9545588b45d963448b1be165d882ac46f0e43460a5d234750ab2ccc7828928caf42ed129ccd45db55225f)))) (k 6 15 0xb16242ad5558d6491a2e286695a72a5d57d625b9564391a539a6aaaa2b54a1995ac8f20a4c59cc144ac7734af48291729cd233accac4f335)))))))
  · exact (br 94
(br 107 (k 6 15 0xc32ec12a7b52c82a328ea5c6b2dda6918b71fe2644e1620cb3619f69d1867d976578fe4fcdc35a6615392c1519698d389a165754945df68f) (br 110 (br 151 (k 4 6 0x50d4f48c638d155a2f132ecfb) (br 156 (k 4 7 0x23e6a96aab134f48ba3305) (k 7 15 0x1a4c95648bcf5494b5192264d52b9b8c363aa67fd5c2b3619aa3298e747da2620b35464fbb0e4c12b89a765da17619aa9245e7a8ca3b8912b9b9fe2571352d3b48d0b5252d464fbb0dfc42d354ae6ea99fe1a4c95648bcf52d466c36b23aaaab24667a89a0b43))) (br 86 (k 5 11 0x11d4d485a56899f669a3c9b9949aa27531a6c727a8990eab26aff) (k 8 15 0x1054f41ae0a4e92a438fa4ddfed308fa5f3525f2d4f5571348c24aab828ab89c2c20e16919354f626a32328ba763fe564ae6e54d2b8fa264f50544d060835291aab3bb0c8f8de4f93548d3b4ad0b15e4f9463b12a4f9266e26669cec449a30b0af82a969e84c8976189a6f2b09e699ed1e0de85a1c4ac4c8cabdaa48cb704ac948a68932910ce4bb0d3a10a4491e870d14ce0a3469697a268ba4447b0d56b325a9e88ba333d25b05495371229d226ab35566fb))))
(br 104
(br 130 (br 150 (k 5 9 0x1115588ed45462456e5ca344391e468e236912b52225c922953369da56859f644cfb21d2ea5) (br 142 (k 5 8 0x4acd32acb5294315a661a762bb453fe57432565755185d5d2f) (k 6 15 0x4d6c2aaaa35d50d2f15546c45190abd75a55466a8c8f48c935250ab30ca592a32469b45b892a88b38ba322964b3d151b0a5e1671347e8aaaa7a8ca22dd))) (br 142 (br 151 (k 3 5 0x2ac599aec34ed23) (br 95 (k 3 6 0x42ca32d51148d57) (k 7 15 0x31446ad4dd16b5991e1ac559324fb4c99acd230d6c3a18d342cc3928d730d232cc9b9ff0babd2ca5974495662cd4f0b353e174baba869da462ad3720c5aacda661a1c2968664cb788a4aa3256294b5a1a4b3d))) (k 7 14 0x349b91ba34d8626a586295a6ec4d2352e5e9ecd4585394bc692966b8912f9adc411aad5756d4f4693766a92d646e98a96ae29908baacb3899a617c492de5a2972d5aab2aeaaa2264a97e9797c4916a979d4b79a89d574959a6ad4b64a2da2a8d2cacd559555bb11)))
(br 99
(br 125 (k 5 10 0x2948c89d4b53d92899ab86e93a96e153f0af3fd5661d7673050a555966d524ac9) (br 97 (k 6 13 0x3aa226493a4cb747d0ea64932a12e52503db751e3c93229655a569d5097b1072b52c7b5cc144ac95d5d2f82a226493292a543d8ab5092aa5) (br 85 (k 6 12 0x1054f51d354c52b4a50ea829aa8e91d354e65794b172868b914429125694a611aa7f8834895e52a644ad7e4e98a4455a57856cad4b25) (br 105 (k 6 14 0x47d1452daa439471d1ab3d4d4439469ec949ea552d10f0507d0eb254e92ab9099598995093ec52226493ead) (br 81 (k 5 11 0xad5984ca44693fcb95fa3f0b50c2fcf685c8c3e9321d8d713) (br 133 (k 6 15 0x256509128f0a6bf1174cc7d438874c99215c534992e21cb92bcde5bacc5f882a3d575998c4396e1846f4991d294fa6b256899121bb614ac89599cc214b9254995f8ad21c9541448afd667b) (k 6 13 0x23a8ca2228b5b52e2ea49ec524f71f4dc8ea3288a6e8f8b95b9ac4c862a64b74893d3e90545d732b23e97a924f51795d0c13a3ea7a96a4e56418d7130a19ed6723)))))))
(br 89
(br 154 (br 97 (k 5 7 0x2549d4951d13a479564bad46eab65591e3799ca292aaf) (br 146 (k 5 12 0x3cb54955652f2db055f40d35f48a918296a6b9aa9d0d527702518d5326b297c745593aad1933d) (k 7 15 0x27aa5a7d3f2fcaf20a9ea26578526755ca34bc8f091285ba42a7a9698a8e95a5653d6a94c2e8da6292a969ba569846aa6e474d55c95e6b9bc1ac7b52d3b0f61c9464bccd5748c226e6b0a7ad343895912b0d7428cb53d25e9ec749d5c85fa5e754149f26ec93555e27daeb5))) (br 164 (k 5 9 0x13d2b55911748d199eaaad514b50ca1d64bfae92b50e2e618c348e5f1d) (br 169 (k 6 12 0x12525a4b58a21d131f55a2d4c5555bb1112a628559338b5c53a24b5d55539464da46545b68b5264c39693913ca32edbb050b596a8a9295ac90954bc928ee8ca1cda8989a52d7d4bd133e93ad5) (br 139 (k 7 12 0x374c5067499452bb392e939368595c46d214959e89cd645d1bdbb0517d62d45829bb111514c4ba3ea461bd7d0d25d48e7a2fd3ad504acf5255746d6a95a6eb249e9454653d6a92b4f53f1933b928af5fc9f4fe86186abdc65f1d) (k 8 15 0x9d2ed3d3ecdd20a5fa269ecac9b9565c919275aa2e45463ad5959b45aa22859f62329cc151d11d9b9731123a89a7a4eb56578513a6a84cc1511324d595a54c3a169d93d91af27d8d54153d13d9997e829871d95dc447d192971151d3b699374ee464e561859f628a8c896ae4a5cde4a465459c9475c6c305226d51475160abfa3ec4a86ab957057e0e7f43a58af5fc74c91054757252caf255052fd136ac46575d)))))
(br 79
(br 154 (k 6 12 0x2fc4ae662173345d7ea9aac834f42758b4c4ff5fa3ea311f9991d4f64a8baec5aa3a2554b4ad8a5095ad32168b97669a6f23) (k 7 15 0x3fc9197669c5c4c91d3749e9b62e45c8b9910b36e3c9e90b45cdb7b1fe6a8fb42cbb34e2e952162c305355f669a67851f64f4ad4762f711f6858ff69850e0a6abed332ed2334e2f5d24634e2f532c2aba734911145cff998bf1252ed7e82a7b33558d52e4314b9828f29eaac8fa192d3745caaea641895354bf498bf85839a66a1aec82a7aab126bf7d9a72b))
(br 139 (br 54 (k 5 8 0xc49a6ab186b91566b9a65ddbc6ed4cd52a6495114e93d5c9aa95) (br 49 (k 5 11 0x5a8ea4693b05494ad156dd1a71d3546489aa335d0e33d2760a9289d34daa569ba95) (br 44 (k 5 14 0x232c2a7305324d50a1255514660a889935d1aa2553b35494528a2928d2649ab3d1f455b751d) (br 39 (br 74 (k 5 15 0xc916150d5146511ae8879e93b0513a3ec94a5354c52b4dd) (k 5 9 0x1132266eb0c5598a56beca348c5cafcd72262ba7eb79aed3)) (k 7 14 0x4753112544696218deb09ba146bf0ed748ed246191355976698ab2ecd330e5735021e8a8cd760a2c262d74d59aa4a354fa1868ca4b05444c93553a10f054d4c9294b9274d59e925568bb6ea542c34546535ae98a929aa3e8bf4e95a6e85c9aa39aed132acd330cee45))))) (k 7 15 0x126b589850c4d4b48d3b619777b226419a65d9869298c44d8669976919dc2d525314fb1767dafe5a568bb2fdba26b139ecac44c9db0cbbbd9133191348cee2ec67c4c64becd308cc15255ca22c395d74619a655d4b24b054452f44e6b5312f9ad242ed0b34e573f)))))))
  · exact (br 99
(br 146
(br 125
(k 7 12 0x5597b1d27aa59334b68f05139516e6d1b2655ca8d7e665ec2c18b5fac9aa8e91d42d7a23a8ca73d11866aa7a5ed64b182d7427a5fcae3a7fa8e30cb98f8b982dc4294c39ea6255d5f9c8c3a295ba1c5c294b9a3abe64a321fe2e7fa873f)
(br 133
(br 95 (k 7 14 0x8f26b6d574368d71d4f52d12655997530cb1ed0e5c95e6311e3d88f24c7b959564c597330f64c91e389392250e14c6f1b896224992a8872f85326a7b7f8992255e64acc4a912569227f9052657245d4aa3) (br 101 (k 5 9 0x29499099a2a8e566729aac45697aa311f5291f39a3a47573050a5afb1f3d) (br 143 (k 4 7 0x93d19a64e5453fee75d28e96a8b5320b35) (k 7 15 0x449a2730abafb5f331ecb91722e55e379fe9334c34eba9a89f1cd5f34c93a985a456e15a6a9d7c54d1749ebc7b22caf06b22da63db3e564dd4b1054f656a5b4c8b28efe06b24e56d318c8b54ca3ada3c265224397264869a1c4ca4482ae51e5cf1e1786891f5f27ade11e51a1cb7ae58f3785cc1511272d526456b255e1325589e35d64aca1c4aa5a4e95ab128dfeb3))))
(br 105 (k 8 14 0x565331734b2aaa9b3ec8cd4969626294b2c53a519aa244b956c441aa5ecac47f0ad0d7535ac895d6575b4888d2c4aae29928c1eca34ca6b595c8ad2cd931d1694455330b5dacaeb190649732b25771345358ecf4a9afe13557eb74f0b921e9f53479538f84d53a56ae443ccd9647c5cacc43a6acba5899a8eb35e47306f16b8b2dc99132c54e82fafe9d33ef25995ab911e6795a68b3ac395c149591627d3f15d6f6596717) (br 97 (k 7 13 0x272a9dacb71ecab52c830d69889c9ac7b52e3ed7b2e29f054651d4beb68f1af238ee4788f2de3eb30acc14ad2f482d7cabae94b2aea688cdcaeaa6a5a2e444bd167173dd0c9c8551fc6b478faa188ca226b0bd4a90e4e49982944375084466e4e90e82a7baf50c82a2f795c90568882bfc51ca2bfa3c82abd672b) (br 149 (br 101 (k 6 12 0xa15b53a8e8fa1f6e6932e643a0c1f526a39052c4bf52d3b530abd78a9973054451daf8c5a7ccc27a66a391d7fa969fa7b431477f8b947a7eb3) (br 89 (k 6 15 0x56428a64b9132c92a628e9bc74ad4f49dacaf2565794c9339c839adc555cc1464962a98aba39474dd3f4e60b19036ae58a2bc932396f1115eadb7f17) (k 5 9 0x532dc5895382a96c518a4e97a8313a8915f99906ad3449990649aa6bf))) (k 7 15 0x172bc913354fc24e2f7317aa3126a3b2e8fa2f5327eb9a3eb315bae85cc151d9ab16416a65acb723c7b2234b8f9539b96913abe8b3568fb5323a27d3d4448782d742b51d47d055cab244a73352f59622c7b52c528ea3e95a1cb2cbd518a51cc7d18a870b78fade5fa5e7facd57330ab51eba46451a7e58a96aec44aec74e99694c65e9f93e4bcae4bc9fadc5d9743))))))
(br 94
(br 110 (br 133 (k 4 7 0x89a0a8b2accb15aa3123439f73d) (br 125 (k 4 6 0x11347d2b5251d27a8ea0b17) (br 101 (k 5 9 0x4d49193245a2e8722f1d12b89a2e8e9f448d1d5a8fa8b9329116aff) (k 6 15 0x1872b11723d87430af359169589aa8e159536b15eb74bd4307e5ba875d4ad1755c4c1ae26a322723)))) (br 101 (k 7 12 0xa34a50b48d1924694c4d2f09691a165657b5c45ad252b89a3245d0b4654b3d16b5aaba23d55a78b552e662d4fa2be4fa5f332969995c91abb5b8b8b54f616564a9d7e3f3516b50cac94bad67c94dd50e26a52a1e7a1d4a54d54645d3397c74359423f95642916564969753543a3a22ca310e3d90a459846b529ff05) (br 125 (k 5 6 0x46495cb43a90a4ac75050c32967a28cab4f5aa55e0aa1) (k 8 15 0x285058ea2e85cac415a6a1851cd50550a171f3168fa860d73d0d70516b29e67a8cb72a6721ae5f3550c4c8f88baacad22e2644d1f8597c55986156959d51d1550550a0c8ea6a22eab22d0b30d1d0ea8350a248f90510ea195a8669a464d444a568ca0ac320c41586ad89856a2c22d5a698de6b518414b145ab499a2e50a8e168f23e11961a865608eb0e5aada1a46286c32b44c5872d89894a322c9ac7b5188bab61695))))
(br 150
(br 130 (k 7 14 0x2a589264529327d9a2b92567da7e4a589265791295a52257d74fb8592b4d4adad353898aea574b515695463b612a6958bcac72b44ccb3ee16625514a5698ed5ca9a5653d5328cc39a87dcfd534d4ca9975d85ce428ea5aa6b3166c332e5653c67a63c1151bca63a7262a389861cad1369c4428b3529f5389a3b2f) (br 142 (br 151 (k 3 4 0x50ca1a9f23286c3) (br 95 (k 4 7 0x1a2b31a25ac2d5732ca7c8cb0aaefb) (k 7 15 0x5298667ae4a1d247d996a1ca434f2b2874b6183251e8f9674b4ada62ce4647e16089b8ad2a4b2a75265297da547d8a1b0cab5ac52becb5c2d23a59e469a468586294c99544d12166f2468b6fc57cd165a17a32be50ccb699574f23e59b0c1975d4d7136ba5a1cb0854a52b483b5d5155aa48599d4ad33cc92652a6e94a5266aa3))) (br 110 (k 6 11 0x1d56e2ec4cc2a565d55517998ad6ba4a92b619a31115550caea45955b44ccc62365129899398f91342d2b88cd489a16c9) (br 98 (k 7 15 0xbe4506922a2cb708a1233edad94915165bb42b10a795a5bca6265a43eec2abca6167521657430361a5a7255e930b949328cdf485a4697d94b2a940ee720ecd19789cd756b294d18596b8fcd4616724e444d2fb892b794c8b92656a4fc6fa78af295a311) (br 82 (k 5 9 0xcb216899f6bf222d114f465163788ca2d8622da27dab4b7) (k 8 15 0x9a97e9ea469783e98735899d4b8a529a93589a461175d3ee168cac44d5454598668c44438a334ebaa7986c92469ea5e17293143a488a36c8cb70f224912a497294cd6261e43c9d4599a31309f5ca723c974a7cbc8596665afe222246d2e45cae236c453206d4d6221f616cb58889a5eb364ad42ce229a9925886793e3ac448c9f6b11316190ec956a5416a5bc4d230b594c2cea2b5628c848d3f13e755c912b5889114c844d1f6194685ab5929d))))))
(br 110
(br 97 (k 7 12 0xfe4e8459f69594aca990aba735d556268f9d450e2e8f92b8ca5ec92ae5168691855d0d57958c98bc74caaca4e5292656a5acabaaa3b110aba9913a5af67d8af3fd4f1fd313ed1f95959297118bc1420b6b11651912aca52ab89a9645e564764735) (br 67 (k 7 13 0x11d53d5b2231f45ca4a2e45ebb430d1829aa948d18899222ca8b4494ad66a1ab3515711ae8ab32e2f13117a18d145d6606f62acc7f45a2644ca1c7d5b65cac2ba961791d15c7f6587560d472326a1d4994a48bc76c22849d28cab6a87facc9eb2d2b44eae13331293352929ac76230b) (br 87 (k 6 9 0x3a933132264a9465099222d134ad32b31294444451254cd4a3cac97a8688c5e26ab0d6a4a2e9192332626fb) (br 72 (k 7 14 0xc4a5f1da48f2348559671328d239ca627514645c8b2d55637c447d8691f63ace51955c1423d6a3e93e0ee519675d23c6d414d12931d3a911515191f685c153a2ccb55754962a6450905265462622ba894e66b130e32b3ed56d5) (br 137 (k 6 13 0x10a54912ab0a9559f651a7c51adc216b748eba5745a21753a29734f6628ba56993244ad568b855ca5353a92b35532649f42dd32449355095235535324fa69) (k 6 15 0x42d4b1acab32c9fa8d2f04ccd1829054a97f2b59a96a184aaccb5c7d4b1164fafc5faae169189552d057d8fb2fd462ccbf22ca327d96ff))))))
(br 130
(br 142
(k 7 15 0xa8a8b573556115734e8e244878595730e6e196ad97e7da6e85987570ef6b99d741a6619f74b1a7472ba7da1737ab8baad7595a5aa05a996b342e8f5d53d37b08b8ab2b5d84d51867dd5e8a2b2b4d5d61354c1aae99d167b2b0c332c95c2cd3a28c334e7a4ae6717175859a73f11753e6661a7f2f)
(br 158
(br 151 (k 4 7 0x2ae264cd5b65987172265ccd53f) (br 140 (k 4 6 0x3eeaf5d0b38bab3333553f) (br 133 (k 6 11 0x5644c9592b569545a2ae9f76110e5aca157b542e48b2b4a1958a12b4d18999657df7571665c87da2ea521cda45d523ee7e1666aabccea1ebb39) (br 137 (k 6 15 0x2662af858b92a2ccfb32eba689aab0d642ef573562eb0df45bcfbae87dd5d2b60cb334e2f6b2c3710b9276ba95d1c197571f761aeca535) (k 4 9 0xb30872953999b2c2ce56c334c659674b186fb)))))
(br 86
(br 182 (k 5 9 0x266586962d62685d4c8ccad3f2f2585574beea585574bf925e76230f325e68b35) (br 206 (k 5 11 0x52aaf354a456469a289fb4581274c35a653614644de8b110d29497245cadcce6a3ecc333d5339) (br 222 (k 6 13 0x2e565564be9195662ebaaca2fb314a70abd94556529b89110d2d6ce519959b4619f6a922297a54d1) (k 7 15 0x3ee8ab94c5292a5190a54c545594da5e55159732548b39ace44d626a5cbca5acac2a6aa8c44a2ab21f614a6f999ca324a8c33ed5229ea9ce43ee7351254a92a311c2854ce6f64e519515590348f359294b99c95385255619584aed31156561546e294961253455e5512e6a7b0ab0966bcce66b7d))))
(br 182
(k 6 12 0x4d48ca6b575ad1128ad531498a324650bab93165a6a2a499564d55555d54454d16d6256b334468a949aa52379a2c53562213189d4c98b2cc34d53f52e5e6d)
(br 54
(k 6 13 0x14f9cc5d0b46465c457114f566722cc95a2cad290c35489294cd42334515b89a17294d6ae51551b585098a31616916f4aa8cb45042a84b33ee569ba9e328a132d8b599c92b256b33445ab2e235d)
(br 190 (br 38 (k 6 11 0xa1244592c295172349fec50b91a499a29852b2c496288aeab0d7632446522e4ff1163ba95ad1725083a7fd76729d) (k 7 15 0x26a88ad6b0a54349195c9fec50919ca8a4ab5451d374be324ad5d326b4dc59d2ae88a552fa28a9b2c26717c2dad7b3ed0b2b23fd4fc2cac95eb495aa685aa40bb1342d6934a235d9c9816954511342d2b34ce5896641a5892c45cc46737912461aa66a30a4aae3133ed1942e529d)) (br 151 (k 0 0 0x0) (br 214 (k 5 10 0x4a5354e41f6bfaa89a3292a4acfb5c8872e59626b615ad8b5d) (br 38 (k 6 12 0x2563bd15114644fcfb45e7294e15712544c8b91bd42244b942986328509464fae4c3244ea10b94d5d6b4452a2e5951a4ff628d2b16ab906629424aa443ec995b89250ae459b0d3b5d) (br 30 (k 6 13 0xbba8f852de728896494aa5712549ccd4b099644eae564b99c8aace6221a4794e4915666a5854f4fccf4dd398cd7531) (br 174 (k 8 15 0x2cccb344b9284679948ce749a9132fcfbabad62cd2b88a544452ab52527fac2a8a32b58692e672c509194aa22ccc59cb549c97e658b75c94220c8f2fc4d50e5cb2cca1f6bf4673a114a9172ac953390a122ca70a17248ce4ff4a49cc658a23294a6b575acd54452a9d14232919ce89ad5d6b4452a3fdaa2e58a33a50a2291065489a4499f65b932b914259b0d3a0d2329a8952744e9045092c3c90a4e97eb24a551445352a8b33eca132c9da2821d42d52229d3496b445197f859cac5a8a142b2cfb5c89d2d58657874488f2688a10d56a329522e4654289497e7dd5d114a850a1cc32e51927294e145f9f688ad66aa553a2d) (k 6 8 0x4d4595c495196859f6bf26ab8a7e7d9dc272692a4959a8a94d495a2cac4fd2928f39c28994a55319))))))))))))
(br 106
(br 158 (br 104 (k 5 12 0x1597253928aa89125669242d2f48d179c8fb94ad4528f46056d564a585a5297a468bda48bc6555) (br 95 (k 6 13 0x95d8cb33242186b1ec9385a3242cb38989551956af2748595695a471d12651a9424e163d847c2d134651d5995687) (br 125 (k 3 5 0x4aca793e4ac4ca5) (br 74 (k 4 6 0x59c4c5f232858fe8711759abca5) (k 6 15 0x29e4ca6651ebabdae28b8be95a6b1310e3789e9784c916509470b1332b48d1757a320d6af17e26b325691a327722644d66890a54651d48d26519a615d3a9323d926af0bea8a1d668f))))) (br 142 (br 151 (k 0 0 0x0) (k 7 15 0x4dd1999acc45d3346567432ac255175996b34d0e1326987223a2eb3a587921d572b13759a3e2d75995c2c59c8c45d195195628d4b25566fb1f615759525193c90b439230f30b5192ad10d32ccf234d0b132b343868c2cd34ab1434517292b54ce1624c154c5439feb32ae5628c99a44a57d9494dd3f4d646bf)) (k 8 14 0x4648b9fe97a17452aab29433908cbed95a49a29fae22a7292530b47d194468a5253f5c494a168fa3288d149a0c5a2d2459912629b4d12edb489a5659a8a9c9396288b2cc6f26691a3e7d1665fad444d2b23d233ed3c89a46d1b6cd4a2a523ee3245d2342c7fc6459a5711be92948d0b1f7192aa68c452bb695922444d1f4ad424e6fa64cccb5252d10872ad29898a1255a691d3c59c5e6a9d22e8f9fe1571334d233ed4b948a39fe15e62adabf586162fe2f39a291334ca797e68d146d888b52fc95314a12468f9fe88d56622fc8b99f130678fa68a441327d138922691d6448d131ccaf1f543293266b5d)))
(br 98
(br 142
(br 151 (k 3 3 0x2d33319723) (br 95 (k 5 9 0x1325596b23e56b317d5a6c2b1a670b48c91bec99b06919f757) (br 74 (k 5 12 0x5aad32b2bb1908745c9f33eb29488b4c8a10f4ead3167232d295a2268c2c26686fb) (br 60 (k 6 12 0x19323c45e8acca9f59216ada56419662ddf642cfbc1d5cab8d347a1c4ada655a167ddfcacdac558b315643b4e56918a2d65f743) (br 67 (br 193 (k 4 8 0x296d322cab326bf91eb5a872b48d0b) (k 7 15 0x4cd1150cc9ac65ad114d6662855546686cb12ba188cd6666ab28acc852a887e55ca4ab343586bae5943264754452ed30cb2ce972315a68ac30b2965995685a46bf856d66d6516222ad23a1eec1bd0b566c2bf94f8886b464ada1eb432d6b56c83c992b56d6b445a65ad6185a479f2c288aaa5a8d14c94348cb342d72b4a3391)) (k 3 6 0x19685a4cab294cf))))))
(br 170 (k 5 7 0x5f62252a741a7114ecd488913445239adb49494b273139aa335d) (br 174 (k 6 8 0x22ea391751e73595c4ac865c4d0bab856ccbabc4cfbbfca4ab996b08abafd4b1239cc4cea2d41e429c8a2cb727289df56335) (br 78 (k 5 9 0x22269030a1cb92d6225d1112a6fab8ada94a64a508bae4910ca2dcab50939c89a6221454b35) (k 7 15 0x25eacc5d2312f9aab294c4c94a7319068ca4a5898d18894b0be9f6725ce5ea5c4d2314f57d339cac31f14799a9f119adb450a6a0a91befa253391a4a99aa1caf3fc5fa5f653a8142ac8a3451ca3254a1c692bc91888459b4998de245168bcd5620a6b1b2d4348c22d97130da4b8fe2194245acaab3ed4aad)))))
(br 86
(br 88 (k 0 0 0x0) (br 158 (br 142 (br 82 (k 3 4 0x42d2328cc3) (k 6 15 0x1f4b94a4605515155230c891c865aa6d2a48a8cd5495a9723c85ae2599e8a527526a4292ac90ea5d66a4299269)) (k 3 5 0xb9525293245d)) (br 162 (k 6 12 0x4e549272a48bf949727525ec90d25c87dcdcc92cd0b3c8c322ccb2ad0b43861d0c4fb4cfb42d2a50cab2cc8bbed0b32d46223332cc835fa5f1d) (br 142 (br 151 (k 4 6 0xa7cccc316621d972314945d8665a4743) (k 7 15 0x1492e4a49729a9446929455911324889b5710ba3ad24d15a8abd666a2a50a529e419655986599756a2acd26490a152b322d0b2ac54b0cea52a1c3c97210e8bb0ccf27cba21d9230c9f21cea52a54142a958529524953a8a5cdcb332d1f9a87552a8c1d5163784eacca132e2e112b327d6a45df6bf)) (k 5 8 0x181154b91222aa925c9748b9290fb392e6262db1348e5e21cb95f9d489a5ec9)))))
(br 82
(k 7 12 0x725cdb41f46144d263d9869d1733d3241ac87297632568bccc3590f43658552a519518d145c95a6f338582fee243b2d0b9188b2ac95ae46b28691a56d1619452d44aa7a5fcac61ac6a1c5c5f94265a8aa1d25f71d)
(br 74
(k 6 13 0x324b12165989f2dd292165fa1cba222b95245f9647d8f6a93a8bf64821c9f0fd175c99e3ecb3a48fb9497469a167d96e993256b1d)
(br 142
(br 66 (k 6 8 0x1170973a933710bfaa8991a96f4a6b2074c93ed7433d722e4793aa2228993350995c8cb42cab438fa9d) (br 62 (k 6 12 0x1a4c9172688a12a50e97946752b22a4ea64cd45255d44ad294972154d31fd0e126cb1ccc32ce5e1e4b94a4c0b44ba2e4594bc7928992b5) (br 58 (k 7 12 0x4c8d25486a0557355645691642e72211c55aa94499a2e7d986a10b332cc3525291265799e4fae4d64f4f2166858feb94a41dc9349126918f68598655a250e266cb4ad2342c9f3ed7e4cd4348cab30e5eb5) (br 90 (br 100 (k 2 2 0x2252f) (br 76 (k 5 8 0x6d4397e3cdc45910e9ea5e2bd7ea2d24aa97eac8f35d) (br 68 (k 0 0 0x0) (k 6 15 0x355542749f4d4595155d5cad2a4a52308c3368b94a45553d248b3491b44ad3d1dd733550815526b32fcf25d)))) (k 5 8 0x30eaa1aa1cbf4bc5f9a22dd22284a928d0b439865518150afa34d23576aa9e85c975491a99335)))))
(k 7 14 0x6252952d2f2fc252892e4fa368b0a93894a67a4ec4c52e27230599973dab89d9cc2c2d75d1b6264ec7c4e5292e9132feaa07baa9861ec9f30ccab9525292253b110be9f46d2523ea8aaea729d13b3d65ac49e92ec9))))))))))))
(br 106
(br 92 (k 6 13 0x7747d131254cd422ed332b54d3f16a16b2b28d1e278deb792b8f9fe1f48d14682a475da9899146b59facd17) (k 8 15 0x11347c4aa969ea268f8ef2b4fc47a5628e3e11f354ae26bd08f1dd0e235227fa7c33e27172465a8574ad0b2ae36a665a97ca1a561d63a176328291d2d6229f0775fd43b79bc2ad0528e22648de8f4384f8de47a1d1f3988f11e4f5bc5a93239a7d1f899332d49a94c28e4a88a7ea4a6a82a24a996a9189645a767715392916a4c65feb30872c4bb2ac8f44e564ad133fd3e4ac8b9f84687a2e8fa36a1c3ba32ff44d6611d59a1c9144e2ec5))
(br 130
(br 139
(br 103 (k 0 0 0x0) (br 159 (k 4 6 0x14b24cbb0d75d9574353d0b) (k 6 15 0x4cd8324c8581dcd128d72cb20cd749d3d6f0b31dc32cee419124aa1d3a245563989d1cdae1cc9135e6a1434ea1c9135cad889269f049cacd7a7ade6f)))
(br 149
(k 8 15 0x14f57c27ca947a8a3289333e9f16aa2dfc62d3d3f558c52553a87099a7d5f47c3a96a45932444b74ea3d66224936885992a9d62a440455857a4aa3c23d1f459529d56b0c468ba328ea5589323cab25c91568ab5a94f2eccf44c4c9244ed1450e9e47a3f330c32dd3a56a4421c8d2651e3988f0f246933250ed0b17d1f49ad52a2d5335ac5ac94bb3b85a92a6293a8f16a1ba8a4f1bd3f2231f598abb0c47abe8fccd52b9)
(br 159 (br 107 (k 4 5 0xfca324a9cced4323eb5a4b4b) (br 143 (k 4 6 0xd12e4acd0c16eb35cc9448c4463e871d) (k 6 15 0x2163fc2f1bed6494b0d2d0b3d96e5190b2385bced0bd794b42f460d65d96e8597f16327254450bbf8ff5bcab16a1d9575b52cbba1acd4f))) (br 154 (k 7 14 0x4cc28da25651661889a169dca599d882e68eaca7aa8c4d535aa8b6117254b0a47d45555a31116d6754b605514f55dac8b34f4ad345755cc942f56a56d5544d4f99a8b3904a5594e5854fc2daea9a2357) (br 104 (br 169 (k 5 10 0x15d5464a94911a2a345196a559b44950b5c92261ab40c3aca249992a32bd28eb5a232d) (k 7 15 0x42c871452dd118fade37891478aeab665d0c94cedfeb312239ac2558cb4edfe087ae9268d4f52d2b68a24cff32d254475a9f2c25cabe47e520d659d0d334edffb7252b08630ecb342d7252dffa323a9e85c987332b2b4a3a8ca52911566d2c255972a3ae84451a56acc9311a4a95a9fa2e64b5911495935de962accb6bc3595793a18ab2e62623a96ae6178f0b8c95727fa5225ab49255ad76c2aba2385)) (br 94 (k 7 15 0xaf91e9121c50e4a94a3a9ca668cbfca18bb8fd4c4f91e08b36d749928c8fad5fe89b2c48a54aca16378a3a67257fa3a4aa277130c0db692d5574e8b51b4762b8ca112b527c6d4796b2d55723ea654ee2d724a9986f48986ad) (k 6 11 0xa1a3e2349d2564a8915fad9ae8fe14ae95d5acdabe9435ad3b731855ce229ca864123e92d84494dab6c6422c8f254b523522ad)))))))
(br 98
(k 8 15 0x89a2335068cd6224ca74899174ac88aaeb084f967139ccd6fa8d162345222c5fead1919a84ccd12d67335899114ad35a5999acdb4b68889629156d948ca26a5a62b888bd5e5216aba963392b29ca2f5717958d866b5d117be913b6aba223135666b552969c8ae92b0b47d331a28b93a99ac8871732b464d12b6224ad3527c9545d632515d5c5494d455caca9589294d52a446272d0992ad662ccb524c5aaada2548b92ac92a86244b5a5d74290fc599425496ab49540dd33599069714b59a9e1de562cca9478d14188b45d979f0b5465a25666a8be4459a2e4191f834387facc5a9264795a55b44d6142b952468ca41b8922e4d73fd6a4acff34666990924a56ab48d760eae5d1d52b1d)
(br 94
(br 142
(k 7 11 0xb49a5492649fca43fd66479063fcab4a59646542870b5a593c252a116abab450e2b5866b96150c9f3d0ad2dccf1d51e2b2a1d25193253a1934b4f57526743949332d5fe9512a598ab4a596568d12b4d223cfa254a12b5197f8a1a771f45d86a3)
(br 158 (k 6 13 0x208aa9899eb505533d6a491b4aa85aaad662b264ad46f4792a4d5295b5596889a9555950a628705b99e8f89a328b85a97c8f559f44d56a9984966b372d3614a6168ca7e4ce2ed726a95a2e678dec3) (br 146 (k 6 13 0x1594cc1475dac9a29f832ebb5951d3f58a733b2b33528e64d2c2448751962a5c2c4aa965894655c5c51d3b35d6268a7e8b8add1d3b45eb319) (br 154 (br 171 (k 3 4 0x2554b2c517) (br 156 (k 4 6 0x48c6888f47e664cd6b1316b75) (br 165 (k 0 0 0x0) (br 172 (k 1 1 0x161) (k 6 15 0x4dd29526262faaa993139991367d0e2531345d6a16b752456d6052d0a459303295e4a9325465d5332d56361))))) (k 5 7 0x12951d3912a2d562a5c2c6bc8c599a3190b73265233e4713)))))
(br 90 (br 88 (k 3 4 0x22ecb27c95) (br 142 (k 7 12 0x9e95a2b5594f692b30f2a489eacd73351425583ba868fa4c3691a8f5c9964fc6f47c8f2ac75275661568733c93274ad4fcac27d2b5993342dae2174f4fd97170599565d1253592a9ea3572584b911e931acf25753f45e521268888a79126920b32acd62750eb91649e9e4a1a2294d24ead1) (br 146 (k 5 9 0x85a2f594f44d62e8fb24649d48ba7e8fa6427d17a5a6a2e5a222e959135d2757d266b311) (br 158 (k 4 9 0x25381326c2a885cd86ea858b94a4c945eaf35) (k 7 15 0x1671144c89cac1134b35e2289b44648b9515290b34a55627eb695d848f91ecb31244a736b1a28b8ad4f99f1113ec9899131752a22f5717359a2e2b53e5154968c469608fa468bd85575445ca273956a3529095e754f9cd7464db6b335))))) (k 8 15 0x1527d53c9aa2254b0c34a22d126a4d4d29f9a245d863e88bac51148973251a295a6a61848acca596655b44d62ec7d1ac832a48f0754f5a254ae4a1438d12cc55d619a89f928ea429e4175733d5688b96668a747d4d44c9923ec94548d78b9d4599426895a8d5188f26661bfc11e8fb0c54a4ca33a8490952d46ae49128a99949465295c559ab875229454cd9513f57289295c5593228c946c2928d72b5929d2652b1d)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, true), (94, false), (146, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, true), (150, false), (144, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, true), (147, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, false), (147, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 116 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 116 238 (0x40000100088001000000000000000000000000, 0x4925c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x100088001000000000000000000000000, 0x4104925c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080401000000000000000000000000, 0x4925c76c000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000500080001000000000000000000000000, 0x4925c76c400000000000000000000000000) ∧
    ClosedState 116 238 (0x100080001000000000000000000000000, 0x904925c769000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 110
(br 97 (k 6 11 0x55cff2a622c977f87d265679b95644455cd4da2ecb52b4973bcac4ac842dc8f4c8892d5112548f20d3a2548f56956c712a5a91349d1f1d91f378952d71ab3) (br 87 (k 5 7 0xff24c1d63a93a22fb0c94ee429aa571322244d32b3) (br 127 (k 6 9 0x11329d0714e4f98e89a4c8ea26fb1134f8ad6389354b2c43916548a958a5eab058cae32257c163626b3) (k 7 15 0x4ec4fb2d43116499662a521325965d87dcbd2155883222ab12abb1614a61697a4d0f1d26a2668a2dcbf2ce3a4ae62132549f6b732cb52c44caccfa1667320889152649627d258b731cbf1264cb1ab32f849adc298ee588f64197e7d9cc39b1ab3348949624c89f88992cb20c63a4d0f13))))
(br 90
(br 104 (k 6 13 0xd92e4951133e95e27d1353d721c9693668a25479225818ec44474ba579146c87da5eab2fc5597e5692ecb2ccd35c90b49cd343839ca47d2e6268d082a2a3a2ad5f0512e14eab6c9119ca92a5) (br 89 (k 7 12 0x27cc315e61a4cb89723ca9247c27527133fe528d0892fe3a1a71d83a3e89a6431a8d89895ac2b93663b352be9a84c55ba5cacbf4bd1393844d1a3aae5394a499629a7110ad13e4c9cdfe484c74d5864d55f05) (k 7 15 0x42c5c94e5bb4c95bec9aa0a44446a23355ca42c316e18c8917e992b44c8fa8f10e971ecb10f64ba959644c65c9c658f6733fc9518b0b2fca5498359fc6311ead61856a24c355b1c898252751e4d64aabca54987dae4484795c9f68f0878ea0aad5591349cff2b5a69f)))
(br 130
(br 97 (k 6 9 0x13d49489112951129d1fe23aa9254c8acb716d92763a6aad24e7f87faa58525283dc5b6ae8050b4411e4a54e66a3fe42cb) (br 127 (k 7 13 0x27432d3e195525858ec518e6b09f2a5965b9dc529624b95e65a3c52a628ea548926649a6a55a8665a26a714383b0a54c4951b214491d23b2131d45b088d25c79264a96289be15252253a4a91341c895784692b612facc18e99e1495495b649d259f91349ea6266b68d2a294a9cc4e6aad) (br 87 (k 6 12 0x1332ce42aea4e9fbed071434f52794a8b0b252a2aba9a96713137574854d626b084cc4d3f47521a2a5285b6c6d9a2ab) (br 82 (k 7 15 0x36c314da56b1cbeb452106544d7e418388c2cb478834a89d1f737126c762893de5a10c789a4e8edc5115a5a2a924e6293344c83127bc98e90ad2cb25463b14a2ad2d1549642b58e908c72ac2db49527927e25489b6d3f484a7c49134452149ef2990ee0f6d14191e4a94ed906296f1342d274fd8e217856d863c4d274fd520d931f5e53ac31349e6b39) (k 7 13 0x14353cc728669cfd3b4cc53c7d2f1a66590b2ad8f270c7d3a1615adb15ac71324491a73b6856b458f1b3530a9274ad948b26ccd68a3463a31ca90e6db988b329c9d1524a5a2639b6872f827552bf344a7099225665894e732b4d313)))))
(br 98
(br 87
(k 6 10 0x68d2d5b13f0b0e685a768b4ac2c47b2a489a2e423fe5668bec2e52a548871ad3ebb036c44454a95a3ecff49c9aa529ca231346926b3)
(br 82
(br 93 (k 5 12 0x4451f484959b63b93b195161dd3ed913f57e565f9fe83a4e8fa3a88cc4ad) (br 109 (k 7 14 0x2a479524147a2cacff858c75543f25d312b62692824e630b51e3f4d0b92669a2c61692a0f7d05c8fc97364ad89a7e07e4b95b13838b6c4d458f9452e4ff85cd41fea2b424ccae169d95324e4254d4360e3f650b73e8f2364792a4b93a8b9438691e441ae4cb2893350e771d) (br 101 (br 79 (k 4 11 0xda3891a29c492e9895b1308d5cc84b1) (k 5 15 0x791c46d2b50e14c431ccfa3b9324e8f64791345926c709320e4222c93898f224d62a9)) (k 6 11 0xa741c1cd0e4c93e5396f1320c33c9f29cffa58f6458bf27e1699a4c4fa2613e5694f13458954bc792c4bf39a863fc9d49839a54a71e506fb))))
(br 92
(k 8 14 0x83de453c77bca546393e651f45388721689966574618e836c4c8ec2e6a954f9d43598e3a99e5b9662cd4e5353513a4186b1d1116d9d53e690f2444e62548723a2547320cb38890b9ab6c6da6aaec4cb2ae29aa53214f84a8d689acc9f4b81ac4141d5d59c4d2f21c366268fa4a4d63a88b6d3a8d11f44d2a2553f8e9131dc5bc76e2ae8b751c3ef1e2baeb4d23b715e642476ca31cdb4e41dcd6a3a62958886d96ea3c865299)
(br 127
(br 52 (k 5 8 0x69cfc5dcd4774ac5688f5883f93f075db6c49b1c1ae228e8f29792b2b626b3) (br 67 (k 4 6 0x5693ecb36c54b4c46996bb) (br 47 (k 5 9 0xbb34c486323b95ab31191dd666595a5db6c498cb53d3224d62a916ec7) (br 37 (k 4 7 0x1961e6ca39accc727ca9) (br 32 (k 5 10 0x23479252990ece6b30995993ea707d94a3298ac4ad132a9) (br 27 (k 5 10 0x58ad22ca926c93345166538ea5bc753111a4c8b1236da264752b4a92ec9e5b93a7d) (k 7 15 0x1493649d0b73a8935888a0ef4d1f63ba4f2944532092948f24cacd1a7d0b120e99444fa1908ca4e65a0e889f5321f51ba90b13e8b327d1a2227d4cdb40c9338104a9cd322cc9d2dcad46c74475274ca221f499445892a54958cc44f844c951ad32735996e5392952519589522d)))))))
(br 137 (br 57 (k 6 13 0x1165f926b1274b7132589a28397eb30b327d1a23622514974c5638d09aa8b2b41d195893a264a72749f31cd15fd7747d2724d6f0b) (br 52 (k 4 5 0x4741d391a653d3c2b5b629d2687) (br 47 (k 4 7 0xd131cdb08e838c79c9962b49d29cb76369e7d) (br 37 (k 4 7 0x459a624cfab14748d34e6391e31e1675) (br 32 (k 5 6 0x36c3924c5fc44438624f8ec6db1eb588d9aa230b) (br 27 (k 3 5 0x11d4c432a6e6393a7d) (k 6 15 0x11d0a7238ad65823d26b1444992744caa4a70a6b71628ee369e4d6727d2229da3b3110e65821d624e94e6b0fcd96369e9c93e2d))))))) (k 6 11 0x34c2ecb332d3223d1a1968f274c7438752586597659a6475234be1a65991c7dd3c9f3484aacc9d29c4bd4e872fce71d))))))
(br 86
(br 142
(br 82 (k 5 10 0x688da6c8f264a930b17230d1e7f9568d1a24f9fc71) (br 74 (br 100 (k 4 7 0x29aafa76c327c9308f619b687) (k 7 15 0x14911e5c8a92bc698c2b9224eb890699d5720c20e8627554912a4dc49b9feb383aae5373fe56daa7e2a58e0eaa3ae4a9a29a22ce8fc64792a66a3917154a9230c878c9148c8b91724796c6ddc85b1246dc498e11ab931ed23ca925109727d72638b95bcc74386321dfe0dea5a3edaae461b1cff515351c863e2498ae7a2135a8ae569524a221f425d)) (br 66 (k 6 15 0x172691452e4d26d0b327c5c8a4d23caca18d7434aa48ccd431da534a6a5c8e4639b61264f9a5524486d9a6528c914348729aa323c944949561dd728d18e128f2c9) (br 154 (k 6 9 0x5d524a4b642349d288731914f349b2548518c9144e98ec90a931c9f23f515c8f24ccdcb434555e3223e89dc5512cdb275) (k 7 15 0xa92ea464d9596ba31cd9da90b7071edb1755488b2b1b65fa5ea5cfc5d48a4a5a125298dd6ba5776a6d18954531aea7fa51b658686a68b94a67e1a654862db68443bfc93b28afb643fd7365d2dc4575b65998e2e37531d3f54e5485ae25a4d9958d39f830aa471234d36de1418eb9464da1a6db1b65fa5f3f4ad524acc76145497e97cfc0d34f32db6549662bd3f49256a4dc457b448b45)))))
(br 140 (k 7 12 0x2bcc30eb295949a828b1294cd525469f42bcc39aa52689354949a9d4fb4d2929aa3e2a549175a7acb353eb249a8daa4864cd5493eac4252c39a8a93e89a9f5923fd2730c7d588641d66a0953acd4a21134fcd4c7c4a52b9) (br 137 (k 7 13 0x255455d45248da6a942a6ff4bd0b6d8ff1249d9598ec90612bc952c4a5a484fd14b0a8b3313e85b1ccb648d330c4bb2ca55c8529638d29aa599ec79c94f6c9673518e6d8db3250a328175a154b6d71524d1a286d90e579729f2cea1a3f4f28a63a66a5992cb4e66b29) (br 143 (k 6 15 0xc912f6494a4e66a34c654d652c305c4abb2997351445d1a68a1a735a790b528d330c8d94ae458992948a298f759ac9d31) (k 6 12 0x13b1b66884d68ab912aff4c49990620ecaa53247fac6560db31c8da2ae43ed4b4cdb663bfe5254c9334e4f0b)))))
(br 142 (br 74 (br 78 (br 100 (k 2 2 0x29cc3) (k 6 15 0x618be3e86da6a95d4561256215c9f65397f892a22e4c3248c2464b2b495244c44226224517f71059976b94f92618eb961a9251)) (k 5 9 0xbb2429a85b985b6858bf7d8c34c576b9176a712ed1)) (br 82 (br 104 (k 4 6 0x6d932971734728f49216d9) (k 7 15 0x1dc4ca74571ccab31c1f66ac2a422749721d1320d5236cb236cc3368ee2ecfb1f6834f8cb30d8eb90c730db6558a922cc736d2121d967da3c4389a4c87ea38ab4de6244c9363afc89926c18b92753ea7)) (k 7 13 0xff0ff5997e6914e6886a870d2649f4c307da49926c971584d9525193246b350c31dcb72267da7d7231d1e20e20ac23bb6c9fcbd135988744d2f53854ae4715f9d45c89f36c22499464c9c28fb2b2c8db228b322cdb1fcc7ae8b91a47d21d5216663ae5193266a85))) (k 5 10 0x19649bfc9d9b2989a30b49c42e8a98a4f1f277072569f9a311172c3)))))))
  · exact (br 147
(br 146
(br 104 (k 6 11 0x50cbf25e5c93523b2b4895eb320c8b24c235192b4698ea224660a25eb91a5694e54acb2fe95996c598a8fc2c9c8b9124594663a34a223fc874660ad3) (br 139 (k 6 13 0x28658aecc3043956a52b4c595a0c15a889453b554b961a1649a3c2e491cb91e1052c4c9a19a6bb069923434e8e6933b849a747323d1650d8ecb0d52c505ad8b15d926b30cba98e6c190b49966bf) (k 8 15 0x82bec1ff054451d65a6e1871f4dc5da76bf4a8d327c693253945cd4659f6a594b2ecd69e8ad315622ed430bb8ea0d534450b13e5bb4c8ea3256b0d2a1f6619965fc745892b113b8fb2acbf32c5fa0c6595ad354cc345cac1697f95efb52cd350e0a8ea2247d1d20a88a3f330be9b3338297288d6c82d2e6a4d4b496a998d34893b61c14d52e469a6634f0a5fc46a61571d4ec468ea6a911558ab9ad2ca5dd49acf4354758ea76952fcb11631995acc47c8291f9ab2c7f94aab99832d6705466b69f84e4ff82b2ea6a188f4dd1f54d43618b330c5598a5f9165999664c7519958cb2e68f9cc6327a4f51d5fa4c26acbb9aa6478cb95cce164751f2bac9c2c48907054fdf6c7)))
(br 142
(br 151
(k 6 12 0x618b3166d116a48c5c49a8ec7a1b2d4f2fc45d7b599762e6a1c5d9632cbb5f8471dcbf30d8ea78cb5154f9accc32cb759986a1cec2ed474ed662ad61296c99bb4532775545a2fb)
(br 95
(k 7 12 0x25629aac55a0c2a6568baab3322e63a4c998a63198b42d0622e3bcceaa358c74fc7722d174cd2615245d56e6cb1528baec22c63689339586b2ac7318d8efb2567d847d572b22e9a96b333ed2915649b1c8f4887daac952bce6b3)
(br 130
(k 6 14 0x30d0b0af295f6658ff69a1615efb4ec4696aab34d0b32ccfae93d2969da6f5d3670a09122cb72bebafb4ec52a76cb42ef6d1087a1a769bcfc244c359afe478c3286a531d9717)
(br 158
(br 125 (k 4 6 0x60d6d4aca52bc5a4fa52b1349) (br 101 (k 5 9 0xb52cc9ad549f9a34311e2671731d354feaa4fcc7346868714342e7ea4a6a6b) (br 167 (k 1 1 0x143) (k 7 15 0x1a68f62c30cab47ae49f9a6d13742ae6a8b9971dc8f08d2ded29f9f46a91eaf1aa5aae6561732b1cda6515a328b6123d579d85dcac2e657334ef1606bc1b2e62e8f2bbfacc1a68f16b567065dace562cd35346762eaa5abeabcae67370bb8b98e1a3a13765634e7f43))))
(br 165
(br 67 (k 5 10 0x42c27da29f91614a934ccab638932ee2e61b2c5d86b32d6355916699872b12667976859871f) (br 53 (br 154 (k 4 9 0xaf99e4798b2b554cb53d37) (k 6 15 0x4ec659f685986c70b5375969d9f6858ab698d3a4b44638c713255ae419d567d2bd6627c8d264259fec3aae86678b35d8bb7d9162ada62d5872b0b92acc7599fe31d2918eb93fd965da76859a73f)) (br 101 (k 0 0 0x0) (br 46 (k 4 10 0x771726184f8be379172b224ad4aacc5d926fb) (k 7 15 0x55a168f0f6479164998e2b4dd619dc638d26a95e5c9862e45517c7d2bc914aacc4ac95525664597649bec2ad0b478a60ecbb2ac8b24d662ccee31df6170ab42d1e2ec8f22cc730cee132b52b4c535456a55662ccc7345f6251661672b7d8c53751e354c537495688c33b8cc30d0b478ee2545517c6912ab912ac3598a4acc93256bb7d904045e0dbf57e8e21ace5655a76498b3515a6858b315f2b31df64f)))))
(br 67 (k 6 10 0xb9ac759292c325665b4c23d8b3165653d5565a3f331864f98e688bb4ad0c18abb2acc39588baed2b2ae868fe0d3b) (br 53 (k 6 13 0xa1a6ea2cacd11a685aab3f4d42cdaab291e5c91a6e95a31d8a428afcad0b9a895a86859f66312b319f7a71f685d7c64e5668a7e9925685b3d2b59) (br 157 (k 0 0 0x0) (k 7 15 0x8f266b324c4faecc318ad31a6619774342c63916598d5594c568a92fb22e27c62a3ebb1af47a3ec3376a39165da3eb39588f47e162ccddaee86344b32e24debf2b525f6950b4d46568ba7e326ba23e5f55122d672b2ac31656bb09f2cd7655d0c5592b598599572b63951ae9456955da4becd31f68fc2c5448b59926a1956619a64fe164f12b5992b62a3e69a86254d1525f685976b383)))))))))
(br 130
(br 139 (k 7 15 0x39956bb0c58c7ada6291998c34ed83a19766995eb313ba19168f42c9eab64cd76bf9332bd66bf2fe4789d23cee6891615b3322d4b638a1a744bd3999906196873d2b54a42cbb13aa53993d2a7334ed7f15232d0d5761b2c11291599a615abf2bcc3122b327cd345862a747328a8f1665f94b61354f62b5976fdab0399ec6534e8a27c9363ccccf6589f294932bc631cc7b20cababea98e6cb34e1713) (br 159 (k 6 14 0xb347c64ca5a2893515939496d2b45ceba56b3a912be32fb52d5350d110639a2bf498c6398d6419f70b153465662da5baccd18f90ed3) (k 8 15 0x4c444a6661c442447345997133fc16649a2c8f92654b2e264c52915b39858a59f7132729ec2ccb13d8985a98acb9989322d1f859568711e4a9bac33feba42c9d28a88aa29ed76e2c721616f132967a888d30b794c4c8c90e54c7c9daa2a3c2c89c46ba44d0b446a6d10bf3454f998d169a6e2cc54b0ca9b32baa8b3318654b4e3e126c718c5ed865b9dcd127cadaccd3091498952b4b32a58669d2c17e911cd66619a67b2722cc93bd975a5849ada2c2750e4993e689665493952986cb89824c731ec99aad8e44d574588f4fa1c4ea7aa50936392a23d934c53e911a3a7ae689abe1735)))
(br 110
(br 158 (k 5 8 0x94cd52f166658b321e26564c92533561c5d4726689c64418b732c83899f70b) (br 170 (k 5 8 0xc34cc99a76a1c5cfb0d94e5299a929aea2f1325227d5b45cb38997711) (br 154 (k 7 11 0x1765998655cac2ec7f95c5c659862fd5694848acccb2ecc38bcccaca973b2e6599862ccc39d99699a6f1f11f639a24f9524a517618a5ca4add7ca5a731759c4c58973ac8634cd7ea58bf2dc83899ff0b) (k 8 15 0x222caa62948bf3a962b52569da3e599f64a61689b549ca323fe52c523eca8ba469aa45e729899245d0b44d2f94d141868d4ccd544d39a291322f393fd93625614be522ecc332d0b44e238522e3552f8c90b988ae953194e55344d620bf44e8b191d4d56488bd74a9217499483a962b565459a1689b56237d19227f1145e620d5acc4547a486ac451f44e72286ff8c9312c4c9a2dd494a728986893e5d96689b5498a16225d63225f29a2db4a3a52978a9346761874512c6f8b93b4c5534a63e0d545eb2464fac0a632b889f64c5454a61765))))
(br 98 (br 154 (br 133 (k 6 10 0x45afc952c461eda569395febb135d4564a9ae9ad2a55a4e5792e6db910cb4ad6213e4ad3c5d4d9ada674954e260dc6b4ed7f7d226499a65d8931ac7b2ed7f4b) (k 7 15 0x4cc2b51a4f962b324c95aecd313e2d64ad3cd12b4d63d8a513a56a7c32a3ca96585f95a93459062b4d14ad664cccf69c4cac996438d32b5624ad7e34ccb89c7c4a8d32526b51cd94e85c89234af2a4a537d3653f468a5ae5794a469a57393644a46d50dd6db11)) (k 7 11 0x16695a2f4511342c599a311a2db48ba563453f4aeda8d12b6a8688b345efb4588a322fb4551e52516da9d065be8873a96213e68ca51a52ab42b289ce445eb27fc648bab244d3b42d19ab913bfca68b5d)) (br 86 (k 4 8 0x1291726c88f32cb346c4d0b0eb1f196c9) (br 158 (k 6 13 0xc32ccd34a44694a5899294c4c64a530b0ab4ed352bd6645976698d12d62ce9645cd52b4bc9ac5c22cc933e2e9ab4cfb898bf4fd1717e55b1cfb17e479f6d12e6164ed47227174fe32d5) (br 82 (k 4 5 0xd51a24f8b9345ab6d1aa356177d) (k 8 15 0x88d745c9a2598b3368d5324689945f963555a8acb54b11d4c94a8b33443b9664797268b54599a2953ecd4575666897d4f93514259a3eaad75aa1b234cd12fc932cc6b42d6b354aa328d1924693e59a3e232b331cd11a62ce2685a3f356adb4599a2186b93642c9b25fa5e75172388926ca34b132444d7e689667fb566a9d2fa5899246929564bf324b117e65256ba2c4c9b684acd469956599f645d727d18e558bb3ed135f959154ff599a29d10e58a5e0ab859f689b1cb35f97244d1168db48b8abca517898ab2ecd388863a2e4a95ebf85d75ab45)))))))))
(br 159
(br 127
(br 133 (k 6 13 0xdb3ee8b294ed3920f3330e6ecac94a76b6a73190dd95a769ca674d232d514334d63354a78ca97350a592a549b74358cd38384aa976350d335389f36d971d) (br 142 (k 7 12 0x2a4d3156a58c71523998e5594f2f18e5393e8765d0c2987623ac624d960d6b316693126cb16759dbe86db1b6444b92dc8d2e65ae8e539772f046a570759176a3b6d6615262aecab14eb336ec614eb36accb36e872b143494add78be6bc5f21cab322db958495b682ace6ea792b24cab5381ad2f59dad4f4acef33) (br 140 (br 110 (k 4 6 0xa2acd4328ad59cc8b276cb) (br 130 (br 105 (k 2 2 0x50d3b) (k 6 15 0xb6acd370b0ca52fbda72634b5d756d68eb6302caadb25516e64e6c6fb18364da362c5f5cd5b59a9e3b94e122acadab4a8ab37d8fb56c7741ec73b0aeaa2b5a344b5a56743)) (k 6 10 0x8d1d65694962889292c51192b1458db69dcd4aca5e51e563eca6a4b2b5d85169a516dab341db6286b341da6d5))) (k 7 13 0x19753166c1aa73b4ad3328a1f5ad929339a869b5535ae895b155952e9a554b74d5bb110bb36cd394a62a6846a9a4eaccad166770e2fb29c6d95f99a9e9b94e315f6a1ca412298accfb29c48b46d28933aaece64b05))))
(br 142
(br 133 (br 105 (k 5 8 0x18b315315fc539a256a6262cac568b7aad29688db5cc7ccb) (br 153 (k 5 9 0x20c559264a4ab68a565492aa71115aece6296a5369ebf18a2fd172a4dbb49771cd634eebecb) (br 73 (k 6 9 0xa1ca46597e9d1a245aac689b645b541ad965fb1c45c9f5a4a9949356a98fa30ab2f8d65157e2fd9793) (k 7 15 0x22c9710e5595ebf29c4ad4e731b6cb2563314e8397e6594c5592b29ccb5d96d6e4b398b8764505a79673151fbb95e59db912a6da2f691a39123f0557ec636c57a2c39b2fa623fa92dc98a0e8fa2f864ad0747c9597e83a0a8fd8f662e4d54a746831528b8534f8d131ca9327352dd561764b93e836d87318e4193e6b36d9743)))) (br 131 (k 7 14 0x1370a7559aa5c90e5ab4c6895213e43ab495314558de4fae5b7432ccaf1b645d8c5c966b1b2c698a75988d1736d996c52b29e9b6d350ce61578b17352d4e2acd6d3438b9e4c8b59ec62ccab57cac25c9f6d94e354b951576658a39964bb6ec62526a972db4d5673b) (br 149 (k 5 11 0x2e56b4a5a74ec54aac8b2e620e8699b6ca1a966db2ca59b6d31b3398bf4a676b3) (k 7 15 0x5ad8d4fa5c7c870ab2e449accbba18d32cc2dc37bb8de49893a785692662aed0f431ce3edb05da1d4b36e8667855966db126699674b2fe3eb1b2c5f9766599e0e63791643b6c6db4e3f3b04762d3b598ee36d3b6597e2ccbb36e6e2a46396e2e556db26e6a8bbb195d544bdd14d558ce636d722e676b32766db4c5f9b6cb8fccc62cdb4ed962ec7732e872f))))
(br 92 (br 146 (k 6 10 0xa527ad525f4d21caf0db6a91752e6a5b94b3b2328bddc47e7695a5e7da336d1aa52a22979f68b95b3114b9aa5236cc78fa3288a574f) (br 86 (k 0 0 0x0) (br 98 (k 6 14 0x2229d4a48b8d6b0a54c65294be8b4d111a6b3b75594a2a5e9cdb425319a2d74a6d542eccb21c5ba7659b6e3e98a5288a962754d5b54b858a536d4b8ba5f35) (k 6 15 0xd31970b26295841aa6a1a6617c9520c991bda6db0f2a5acc59b463e978bb34c974ed318b82fe9a36e8a4ac65117d84c9425b95edb45c9eb4616d5)))) (br 87 (k 6 14 0x444514ab4ed2f8298b191255d86aacc4d52559917299d95695c1c29ead23468b16525a9566aa7627cdb98a22354a52b4b54f6570b1455d8f6558bf8595b5cd436d95b2ce7717) (br 152 (k 6 10 0x13544525135556ba928dad524b0522e95b7492894a8a3298e6d253352560aad0db8f9967da1697a56569174ae7aa5) (br 162 (k 5 15 0x1332b5b69da0e7d8ad4cca785c1485a0ed53153d4452f4ad25) (k 5 8 0x1ce3f354bd2b139324e7250cb8f9f697a2e85a9333)))))))
(br 162
(br 153
(br 139
(br 142 (k 8 15 0x412325d67a5d0c565a1661976870b95694a6a98adb1435dd4b57d6765a76464c5545935d4b3aef436d8a1952832cccb2fd7632c832ecbf85e0caaa7a978cbb09675f95114bb5d9d2f554aab8ab4d86264d63e5750530cb4dd66ea69ec265b9468a1aaac2ac28d8c8776c8b0b1abeb0aa6d6499685723672a42ed294a444659b5a57d546d65f56bb1a962d71952d69b0a9a5656752d3d29adba1cac4a8b332cad25cab5ca0a4ad0e2b586d3) (br 110 (k 6 11 0x598a1acce685906648914989331cfb1312a4f932649624989389956af2862b2b1325298c90532495ac44aa366ac3) (br 106 (k 6 11 0x399a224439cad7e6392e24556db20c2bd2a4faec95a8620a8d534828aa6d579133ea76988db25572b30db5ca26d3) (br 98 (k 5 9 0x258c28888d48c4c536223a9354a4973651a0b35d25532b90b8df55f9aa6288a945d966af) (br 130 (k 7 15 0x68cf57d2b55d04192a68aa4993654a988348e6cb20e26284a5254ad619942a55f4d50b528a5274d244d0e2733d9888f254b34d51961842accd1579eca1a160a965a166d9773d274ad528a1cf465464ad618aad7d5150d0b57e0c4e94246a9a6893956a4489986d3) (k 6 11 0x1432fb671a695afb9d2ce599428fe14c2a0e9597fb92bbaf1512aeb79b584dcab264e44ad99d34cd1a1ac35f))))))
(br 164
(br 110 (k 2 3 0x1194bd1f) (k 7 15 0x1f4655b6529dc4d2f4ad1f0b8a773589a0e98a52958c7859358f8aca229490f6753d3711aaf8cb5497a573d2b42bc870c7beb1aa8adb13888438c6a5a77139aa622fa46c4cfb55652958a7c4ca1ca52b859358f8b5a6a9dc4d3747e32c5))
(br 149
(br 143 (k 5 8 0x5c58f60d9350ca1836ce773a8d342ad8f58cc3b9cd553) (k 7 15 0x5acc7ae335232b5a73591bab4b36ad8c7d9d6956696bab27295344a9b68cb8e60cdd4c4a1ad77d24aa9e44a1ac3692d689c66ce17298a2657dc499153292af1f0b11db8b0657a52a98a6c75534a69e4a632fb162a5a26ff1b65fa6a698af1f6b4d34992ae168cd1c5593292a8e5f54766e53070b724abdb14d38eaa28ca0f37))
(br 109
(br 137 (k 8 14 0x1aa6d1aa5d161345aa7d0faa6a14589196aa3498a5459e22948d16aa74a6a62b8a949ba7697cf43651a508512341b49db997ea11b29c8b994df58a6496d5754f8ccd49a9625291aad161b3a6ea792f4d4ea2d7673fd1f4d50e0a4b4aaa5130ab49a68db88b0d9d2f9d943948dcae45cda4a94a4c9a6c7463a3e2ccbf548b3dad115352a29a8510c5947da215b673fd3747f3257c636beaca3ab5d9d1fc79794a49eda53108d4456954d36e256d4d286b5ab69ba9a850bf32d0a43196c747eba50d6765cff5bd4f47cb3a9e8fef49ca2246e849cd366b05) (br 127 (k 5 8 0x3ec97acd3711e7d8692a52959a6b1d23a94c14b9a870b) (k 8 15 0x4a49d5348893b252b45c87f1c8e6544f650d516146aded231d4c494a2292abc307431ec918ea9488a32928d52766a568870e443a0a7b276d320ac1a76a6a6a918e8a1c14d5494535b3eda0abd9432af0648c746c96db9cd54a14259c15192b4464ad82cd488c9586416631f0ad4d4d515a914ecc38f95e2f67b11a68b1ec2a45358ecbc27df62edaa568fb32c3dafd478e8954f4ad49505989315cc9ad0cfb578871d54d2cf1d4d54b0b)))
(br 104
(br 125 (br 169 (k 0 0 0x0) (br 184 (k 5 8 0x3660a88a77134a444532349993fd11548695c93b94c7462aa31f) (br 189 (k 4 7 0x2cf132232909492a91b3c748eab2a3c651f) (k 7 15 0x88a764bd3bb3c4c89a5e5fa0aa1ca42bec195682d9eb254a531d20a6a9115d63a4a69ea3c64a8c7c28699574b92a5518ea724be0a59e52474a93156d88882c4494d3d478c9518fe64476ce94a228fadaa8a3385)))) (k 7 15 0x2fd671f23ea52bcd30b9469aa4c8975b85bced5b0b8911297e59d2f41c3b84e5993eb3b167b18f4b26a83a3e276ce63d6d2657d6f41c4dd667b0b331ed7672ceb7a6f8b16759d6d064a5192d53d14b0537596264b7415a7130f6ad91326f1d69a4a558ada769bc4d2f59aa6ff))
(br 99 (k 7 15 0x1325f9223ec753120aa51839495bacad6a6a6f134bc97a9b1f082a52cb126bf1967b14a89becabb38bfa3c2cff17259986978cb5ecfb52d6d196261576751e167fdc46199659c4befa8cae649b2d6b196499674b89967858a5a5eb79671342dff3514a5c9867fa1753) (br 154 (br 79 (k 6 12 0xca8ff57c91468b9414dd6590641d612b5661dcad69c4c29c62b2cd32ce27110af276859ce265cc6459d615cd6f2334f899ff1d) (br 89 (br 127 (k 3 4 0x2b69dc4d1d) (br 143 (k 3 3 0x2e51318705) (k 5 15 0x4646e96a8295f1a75eebecadaccb4ee325695fb097e2c25fa34b1356de4ee0e584bf2b65f13))) (k 7 11 0x34c6e9728eaa45c9a64651d23b112e5523b0c2548a988972591111ba8eaa6ce6d15669986888b0d3d438ea5e30d3b42c93899fe6323e94a175302e52ac329cbf34ccb8988e9ba82aec9334d138f9fe77))) (k 2 2 0x2e4ff))))))))
(br 146 (k 5 10 0x1a43906de6585344bf52d642c9a395069acb2ab111faeb32c2862162ad229a329) (br 130 (k 7 15 0x1076195edaaf34344ca1a16b1abf972fd610da548d336d4f51c6dad6ada77139a88993b3585aba6391330c899873b8bc646d86da274352e2f3705697ea7cd62636cc785ca46396e2c2b5c4e6b2f22e85a2331) (br 110 (k 7 15 0x9ab0c468ba2bb29be9623156da69176a89da96acafb29257174be6b134c4a19520afbeca52f9abfc68aa697a62fb0c389c1c2c52f9a96ea5a8645c9dae73589a631f0b1a69130c3bf91ab12fe6a126b9c4cbb2adab19) (br 106 (k 7 15 0x50e631708b36d3b89a972f22f2b51c67d69554aad76272904e963351b669c5e265ca8f191194c51722eb3899565d9a71125298a3295bec1b55d535b66895d5b54d8994d1556ddb54a98c7c58aae44ca52bc9eae5b622e2e284bf63c2c26a6cc4cdb2c63297a6288a16ff) (br 158 (k 0 0 0x0) (br 98 (k 8 15 0x1f4aea6a3e9a4ae9d46db324a519aea34991a2548692648d6e54b9495d165992a549588c71b459346b20da488e5590b94696abeca45f6522e69f2cd1a6917f0d4cf8c96a46ac66a0992a4ba34a74b12fa8d0b18b99f8d1a253d4b9aaa68bd34a4ad6a5a5f6d88c4c534a1926b1cd63e47e0e4ac8fcd53789868952a4a6b13978b1943352c450d94a9d362e26a68c7d1788a94a6cc4888bb3ed4a21c9f46962af) (k 5 10 0x12f3fd2b2272934294c1d0b173899871f0fac28cabeadaa5185899a685c44b1))))))))
(br 165
(br 156
(br 146 (k 5 12 0x14a6a95a167079daeeb92bd3d5b4b3a3e63a574f0bed662eb6a9ec32a731) (br 143 (k 2 2 0x534dd) (br 133 (k 4 6 0x26a9eaa7292269dc5d31) (k 7 15 0x535652564ed4d15a68a9eacca49499ea6cac619a66abfe2697cd53d0a8c4d8e979fe1963d9862b5a64595259c4d2f9a9b70526aa4a626da57070349625291a5692931dbb35056b166b4d4f44e98e9b856a74c79ac142e56652b56262aaa1cd4c28da9ac16b23754d17e11f6f2e4d589a0f354be7717))))
(br 146
(k 6 11 0x27d5336d7331c63957431676893ea9a9c2634d60d3baeaa6b3c7c2bd3b6d98efb15f2b1662ce76a7a6307)
(br 142
(br 154 (k 5 9 0x5546ad0c5cade6a98f130d58bcad2f151a7a8689c2ca79715655fa1aaaff) (br 149 (k 6 12 0x5f4b4afaad3244ea54dd32669a62b4ad434c8d5af145d6a21fe86e29691e4c95491aa50b3a18b369b54aca8eb8a5298a9a4a6d26e8dd6ab14234dd3a8beb395d666fb85) (br 139 (k 7 15 0xb5214a5554c527b0535464cdd4bd5f5de865fae62ecc39b8b330e3f8312a529ba4f55d829615ecd96293d59d55a8abe859ec2748f15cee5c95d1b4d13651a18e6ad0d1f59d61556a2b4882d0ebe85a44829935de865f8bf62943afa17572768989732cbb2ad7243986d3) (k 7 15 0x7d9ec89b2cab30ca18fa62b0a27caf31d7b7da3e53c63d0e1613f1342d1f6991f31d5655d474bd1f6584997e57bed1f44ccb216abb3b447d8af1ab134bc9dc7da2b329e2f9519d8b9578b09ab9f53d375bc639aab7e3cc9a7669e149ddecb5a77678f9575ed859782fabb432fe16157a1a3c53d375ed3e63bedfedb))))
(br 143 (k 3 4 0x414d50db82cc549) (br 139 (k 6 13 0x2de8d294ad26a6ea0a2e4c7b5846963354f4d54156685935498d5415a71313d828b7aab356eb0c524aed9d575be6a4f60b3b) (br 133 (k 4 6 0xa6a0b29105689679a8ff639a713) (br 131 (k 4 8 0x59cb334ccb9aa93131fe9ea632b) (br 130 (k 5 12 0xac923295453d689664a4a5556ce9896f4a44999659b1c49986ff9ac4d2f) (br 158 (k 3 4 0x57e6b1315f4de272b) (k 6 15 0x88a9294b755514eb989f11a9309f5ca5663b2c5cacc5c992ac8b9d3ade7f98e346529dad463a5230dfedd0a1235265c966d589a5f35))))))))))
(br 168
(br 153
(br 146
(k 7 14 0x1356aac256c2cae95f9aa9a2d30b9e95ab91b66396683a56c32c26d8cb50d8e1aab0b6d4d2ccc78f97357e6a979699585cb1c952c2db2bdf71d1354eaba36cc74d4d15b60a85a0e4d4d141c599424a9399a81a5669a90b5968c152f468d15c5354acb8a574d257693263aff23b31)
(br 142
(br 154 (k 5 7 0x1b92c2b5324acb1264e4495a9e9edf497922ab9ff55152dd) (br 149 (k 6 11 0x575931713456a56dd47f956dd16a6e92a750b55c9feb0a142a495346eaa51935a54d5c98eb095f44dfec507fadc374991e8d51f2752a3754d68abad5) (br 139 (k 6 10 0x465555a4689cc62b2a4c6aab92c2ab0b9a1a7a98aaa315554c6e655df4aaa16556868fb1c6d9065da3e698db2bd66d5) (k 7 15 0x364a51f685a547daa57123ebb91925e89d7d55b391f3ff1e3275f5cd555c6f63ed2f44f5e1557f95f716e89d5d69ad10c61d91f44cff2e4c3638ff3b861b1d2a20afb2eccb44d0b4f861b1d5257d473fd66a695598d748fa5ea394f42d1f6a9769e973235690d5b49ff5518dabad37db88c9c7d4d23f7744d0b3fd47ae8ad2948caaa8f9f6c76d4ab23e7db54c190e55d86cedb))))
(br 110 (k 5 13 0x1352dc993245f638c747ac29bc4caf1311ecab4ad114658ec3059a77358993544e5698a16ff) (br 106 (k 5 9 0x22eaf9179e93daaa9ab90d14ee168babc9ecc4ff) (br 98 (k 5 12 0x9bc4c6389d2e475534ad1727fa362654e3f350692e48dbe9132be0ab6905a6c4456cc519) (br 130 (k 7 15 0x65a6a9da3e32d2f5b54f888c732cad8c93583b0cc292ab8aba9a8952944898652a754d14aad27abeed42b5b665a17a7638c7c585f62224557a6b6d8b1a2fb9bc4c44d194466eaf054ab46395f3d8b9f683a1689cc4142db1673529cd189a62ff) (k 5 9 0x9dabeac94a64c4c326265de76acc5c6388d4f6faa99ff1118eb0aa71f)))))))
(k 7 15 0x4e888a269d62897a22c5be8b95548d56446b16ba072acad55a47d176acd423eb92bcff4bd3145d196a95b4d4f425f2b7f93589a0e8c9134ecd58fa62dd045996c789a764d44ee272f8b8ad16463aa6622a4c7574c2aba918cc14565728293541586b69057fa6325))
(br 171
(br 156
(br 137 (k 7 13 0x94b1457469c5d496ad542a58a689174c48bd7436c9362a168c9a6171172a8d6988d3aea3daa56d344aca1a175d2168bd24a1b45aa56cf48c8c713a639aa6d8b90ba9885a2e8cb1eba54885a87334a4a1cc5b705) (br 139 (k 5 10 0x12514b3d53482ac6c3186578b2a954d376a6b78ac97f35534995c9ab3b1436397234dab31) (br 133 (k 5 9 0xb9acc94b14f45ca22a5414acb0682cec6aa9aff) (k 5 15 0x2ccc39d9a6b9ab6a7a6e99c1d1124a9e9bab1a632b4bc3fcb988bec9da6e99a5e7da5719))))
(br 174
(br 127 (k 5 9 0x3ed5b2174323b3723a92a5258acc82c1c286aab6cc78ea2298a9313) (br 137 (k 6 13 0x173555b668a5657d31a18db344fb5555f9d95f4a66f1d23b4d13794a228cb749d8d588cf430d8e445296d8c73562f05) (k 6 15 0x1314ec5c86dd0d4d8ea624d4d39dc5c31462aa49dacebaab36d18f5f50e3a6ea7a62caf4c53b92a0a8cbec1b695a6b4f51d438ea770b)))
(br 108
(br 180 (k 4 9 0x4bd3b27a98a9b174ad53344afa8698dc549) (br 186 (k 4 8 0x4f525314b729b0b4654912b859ff35) (br 216 (k 5 9 0x1355242570a68ae29aa14b0aaab88ff9aa929d1359eaaa98a926d2e2bcac298a9399) (br 222 (k 5 10 0x5b4b0aaad125571276859ff3552445e3a9ea32b08ff9aaaa98a9399) (k 8 15 0x1173449f23a5cacc7fa167d922c724a8ca629eaaaa48ff9a93d525353c9b452626839fe859f64d5254653d5553152492a329ea62a49e4da2cc82aaa9ae9cd39749a98e95d3c891ee648b93e688c94a90b3ecff638c3172b342cfbcc93d4c485d3555524859ff352629ea9aa4a6a79369548ca4a2e32b45e3a3fe6a85166859f661ad42cae24a9a29a925465314f5555248b9ff3527aa4a6a7924a8ca7aaaa62a4e64da30d6bc9)))))
(br 180
(br 164 (k 1 1 0x13d) (br 169 (k 3 6 0x1ff254c4dd45d4d) (br 139 (k 5 13 0x5d4a52d63a6a8c73560b3d44531233552ab434a485abf4d) (k 6 15 0x5543071d638a1b16adb1e2631d3d4761683d9c3149dadcd35b63a2ab1d82a9a9e9053454d94a2292869b131d7f8aca534f50d4d4f616db1295853151d4d8e90730e4a1f71d4948ed367b2b))))
(br 198
(k 6 13 0x3fd43aca9a98c756d153227496acf48ea7a98af28ca53050b9c2ca530e9e9d92b8e9ff351358cd544ae32d4a52bcc944660a14989b55319e8ff9a86ea32becacdb45c98d9cb8abe7fcd63a4c64b75)
(br 204 (k 7 10 0x2fb594c48e949465ab3d11d8ba76839ff352a6b8af2aca529ac144c62e7fa0e89935526335518e7fa5e4d567839f695c948295a22f3541555be9556e9774c567614aca5298cad35195a1c5e3a22ebb9f71d53c8ba93134c67b75) (br 216 (k 7 14 0x185345714d5295249aa3aaa92a5694a62a4a82f548ca52474dd496623ecb9aa9192e67a4d53da49b44f62e95aa6b88ff9aa144f50589a4a5297254dfe4d5298ea748ca0a354ad9e8ff9aa4a5349ecac4667b174d63b75) (br 222 (k 6 10 0xa6c5c88a4ad14ad532c298aaab6e14aadc49d91d4ee2e2e54f8391d7fcd5492562562ea99676151754da24753153555b888c9874f474ff9aa9375) (br 228 (k 7 15 0x46a3a2eb549523283a26ad31505226619fedd16d9aaaa554ff5b54d9295a4d4d154d17829059e93d555ba45d2b4d63a6d0d5a6953b68d52b5259e8a54163a4acff6ea149eb0abcac2b8ada98a0aaa97992a6a94a92b51774c63aa69ba1925aafb1d314dd4953d9593db394f30d1d3fe6a4f69223a98986c7262d5585298baa775) (br 192 (k 7 14 0x8bc4445d194ddab3d27a8ca530522e618b3c5e767fcd4b6a0a83a7a97a6a525353163355286b6aaa4f531b3a1611389615593250b6d854b0b3d29a8d6562e326d0cdd474f5315365623264996aca87174bd2b9a9554d5fe94c746da325c616839076a5196893b294c34752f3fe6a41d4f30e5725) (br 213 (k 5 11 0x14d23a5a98a6ea4a9ecac9ed9c94a0e7fcd4a6a6a9ec5d53) (br 207 (k 5 10 0xa6b6cb359d3d24a9ecad4923a839667fcd46aac294c5d53) (k 7 15 0x1114a4be8fb5f6566dace8bc7483a2e7fcd435626a79898ea633d22eb3a6aa9c14b6ac298a7b250bed65315363a6e91daa98a4a51759e0a53cff11945f42bbc766a475cd5b64a465355267aa9f545c57d45d678ea32949539294f3fe6a4ad1798a924759158d4f525319e97d3754d24b2b59d1754d494f47f8ff8ecd7abdb)))))))))))))
(br 174
(br 153
(br 142
(br 163 (k 6 13 0x6392a4f9665489d3553b276916d8db3ebed350a6a54bf36df72b2bcc30c7ac94353d2b6adb629e0aff) (br 157 (k 4 8 0xb09ab1f312fb45d5f07dd85b69ad3d4d) (br 166 (k 6 15 0xbfc2b8ac5255250c521525acb92235b2c4e44290f4c89b2949e4d532a6a8db92da49296e6ab244dc68bfd1a3b8acb6cc77dad305) (br 161 (k 7 15 0x4d45c9b37122f5922f051f62175f655054884659d1fc19615beda4ddfe95e4c9aabe14fd0df48d2d6e24ae325c60bcb2b2b891f59f067fa563658941482d6743bd2ce899f62ce8ba6f93ac92b47e325aec3af10a9292a6a9715a99331) (br 172 (k 4 8 0x2dd7d4d49aa5663a3f2564d891ab11) (k 6 15 0x5ad675bd7b13ebd94ea934d5f2225c57d23f2564d8923375445b636d2a495614f8baaaadb31505445525c57557d7d4451f958c5494ff47d8f4f232b9956b8abe1b37157cff45eab35))))))
(br 130 (br 127 (k 5 9 0x276b5a9a8888929e73131435cd0759a6a638db0b323d1aab6894f25) (br 97 (k 5 11 0x8fb6d352a4c72d49ea228ca4a951b6cb18edd18e4d4d3ac8c1acec69dc5c659bb07) (k 6 15 0x4a93e6dc2cfb09bc64894e5292a865e0c7b26a9ba9eb24f543b6863ce55b53d555351118f354a5224e53d4d52934929354d131c50b6d0e53517252db4d55f1306dce54d4d62620eafc4e5292a3f3b))) (br 110 (k 6 14 0x11147c4d4f657e76ada5649a161ccc7659f64644798e6acd51148c4c24e267dabc4d5294de2644d8e2faafaab3550d198ba0ec30a7cae2283a525ad3b31d2b42c9498eaaa62fb30e26ff) (k 8 15 0x31e272941d1f11f42d299dab257d7d556267f89da52afc4c44e72bba764aeb3171ff0b2b2556271f5acd429eafcd62698913949134ee2e173354dd313263f4d19288a5683a1626f130d34d62698c5c899f7116acf44d5294693d3a9626489a8fe69c1d0b1729bc7daa2e53b252e6af9920c97f95f0b4649aa6f1f92a9a4d4b19eab4a6955949298ba0e8f8aaa331f4a5170966a85b8fa75166d5275722e459b552946c4c59a165dabc57d5589a56ff9a8fb20eff4c4b91731f4664ac5))))
(br 130 (k 5 9 0x9b9f685c945666a2dca963aa69bc4d110db31d231913754e26578accd67717) (br 146 (k 5 7 0x22eb917e2e5b73b2c4589aa8cbfcac962c31ab31) (br 158 (k 3 4 0x15922685a2ed5) (br 110 (k 6 15 0xd14ed5345e5295a6f134c454bfcfb13589c1c4d626839f698a2ea3c444dd1750e269da631f28719) (k 7 15 0x5651911a58aa694c4c94abc556269da8e1666898f1f9a834e9a9bc4cfb95a2236cd947e161a659c4e2e5366244d111b668c2d5e4ad0b7fb544a49d89ab422e4a511caadb13166bf56453ac66a2e58ab5))))))
(br 177
(br 156
(br 130 (br 139 (k 4 8 0x30c54a6a18e6d4d6b2ad23489b745f9a74d) (k 6 15 0x59d294c52f153899fe97b1c0c763ccba79ff3350d5389a8e44e5e9dcd494a7663a630b089a450b6566b19)) (br 158 (k 3 4 0x2168ca92d5) (br 110 (k 5 8 0x232d52a4c518e8b95268a9355594565867f92b32e2735) (br 166 (br 86 (k 3 4 0x233134ec9d) (k 6 15 0x1733693b132bd3b1fe36cd12cd774ae2698a76a3a5e44e521fd69364c78c86dc4cb334e2e4a63ed5)) (k 6 10 0x1134ec44efa52a769d13aad0cf899729ddb416695c4d0b45efa1d55f5f55a42edab51a29a83fd3badb0b35b691322f350b333cd12d66b6d469133fd3ad5)))))
(br 180
(k 6 11 0x15312956adb314645b633555242268bc16234d28e9d9294c69e4ee9a4a54d2cd5f4ed59b894d57e2e4a46ab7e62d35594de571d21668a5e57d3789a9283a573d)
(br 108
(br 186 (k 5 9 0x8ba3eafa333526a9ba8e51eb2a6c743fe6a8ea3305554a4a567da0f3d) (br 216 (k 5 9 0xafcd5314f48ca7b0527b1d55482a3a9710557eda41e7ab0aaaa4a6399) (br 222 (k 6 14 0x28ea9ac2accd495d35494c53d29a9ec75550d53766a8ca7a8ea62a4a5c8bad49aaf2b6a3246507aa935b0a7a98a9399) (br 228 (k 6 11 0x13d29b1d27b05554971315563a41e7a4f60b9926ab6a324769a98a929eaaa5553d4c5491e9b44aa2eb5) (k 7 15 0x17d464dd369ab3528e98a9b1d23b3d26a8ea329ec14414ad9a9ba8ca7a98a3a8526a82a7a4f63a9d554375859aa2298a7a8ea5c4aa2eb516d2b4b5226dd9aa625b54f4c53b5563a445594760a41e7b99)))))
(br 198 (k 6 12 0xa6abe8cafb3555531252aaa62a6c14dd226569ba61a633d1614f4dd4c6865869ea6c744657d9a9ba9894d829354c4ddaa9074ae7a5853d57d4d4ee3b81) (br 204 (k 7 13 0x1594c53b33a8e9ba8cafb351ba4d4c58ca9283a63552ab0512f585774dd4989a5685a0f3d063e9ea4a8f7314f89a2f5f464a9df66aaa9172eec2cd5295855955498d1e3a4c51954c9aa56a4c4ca4aa6bbacf0b41e7b75) (br 216 (k 7 14 0x1ab3d254ad294a6a529ec74c51bb5523294c1498a6a376aa9ea144d5556e95a6291d6a929829554d53d429354c5494f7862523294a62a4a7aaa8d5699b49aaaa82a7a465298e90569a744469a8ca52535555e5194a57182894df55f22661c666a9e93d5c52b29b1727aa3cd63b75) (br 222 (k 7 12 0xaca629dc756d256d49728ccf445d536ab2262afa82d348ea9a9eaa698d54536b25671245d9294a0a51e322e519aacd5490aad0d4f51e3ab6a9a5357182a7a5c4c2e25594a50529eadab29ec666a5569375) (br 228 (k 7 13 0x135554a523a9aa2e3fd8e68b54c51bb0511a3ea7a5698a4f4572fca58e92b6ea1462a0a6a93d1a3054d5551ba8ea5d0a2523ab6a62414d54769aa4a7aaa905314d5699b45f5559a9554c5298e9499e93d82ad45b54d9a87fcd5ba376aa465554a531828a1cd5312faa3d654f55495aaa8bb7f4d8e8b94654941e7b75) (br 186 (k 6 14 0x2268b96d222a49aa64d36e6676fa8ccd42a5595f66aa4a3298b7454e6a94a9a29a9bc5d675b663052326ed5459eaaafa626266a2fa5bd0eb24d531a7931a39714acb8ade9b1d2933d) (br 90 (k 5 8 0x6eadabeaab352aa98a531d41442d6f44d2faca933d) (k 7 15 0xa6a3ad5554952b4aab745563ac51bb0523a829194766a9e8c53746aa531d4b93526b1d2333d3c91d69a146ab2ac2aaa4a94a568aac758a3760a30acac7505555352333d428945b5599aa3a988b9992becd5314449aab3054769aa4a7aaa85999705314d5699b42b5473766a6a94d8e8d54eca52e4c39e93d828aab753d1ff05354bb92ba6b0b1d4b91d2c53d19705355a69d)))))))))))
(br 180
(br 153 (br 142 (br 139 (k 4 6 0x2ea529aa82d349da32489a755) (br 149 (k 5 13 0x15f63d1f0ffbaab255b62c9ac2948d53169a92d3c859375f5614a54da795e619ff4729b3d) (br 179 (br 163 (k 3 4 0x2b2fb4452f) (k 5 15 0x25ec5e24a7b8a764965298d3c9da17614dd3d57c4950ba7a7b59276b0abeb3)) (k 5 13 0x10b3fcd324b55b8a534f4eca7a173d069dc69eb5a6f595842de6e7da165bcd38fd3547)))) (k 7 14 0x14945d1947c4bd536a889b555394a2e8f8ff30e234d22e1594ee26d1286db54e5254d3151e2245e9a44cff41d0b54d179c8db31cc345e33050d34ee2e1a717829f683841dab134c61645d496e80e4a789b55059783eab25cb55058c94d95cf47f97223eb930cff6391f42c85bfdb62e4af41d2f3fd1f6890b41cc321683bfe5725)) (br 146 (k 4 7 0x8fb6d0b4ad5345c42d1f3fd4ad1) (k 6 15 0x8bb740fa68973194a50b45daa2172b45d4a56913345194a4dd629534d1496acf44a4c789a2297a324c5855662f05)))
(br 156
(br 130
(br 139 (k 6 13 0x34c31cd5aa9559bace31d37acac25868697aa7132b2b0ade6a889dbcab3569aa9a873b09ea770b26743534da42cd3c28ab31d5331) (k 7 15 0xda6aa8654c4c32c592a4b7899317da4a8ca16c718a85a5288a3212989b15252dd0b4670a13d5366713495192c9130d22a98b2946552db0931cca7b6ca92cd9931ca6943acaaaff1592d71a31b595855abe9596eca62618f1328ea1bfd958c93b277535654f1337f95f4750e4a14f566de94ac2a998f13494a6abd4785832d8e59c4e5f35))
(br 146
(br 152 (k 3 5 0x1b42955ab6d64d5) (k 7 15 0xc6b063eada7350d331654a5b636cd15f8c513a3e9079e95aa530a6915b35356b220f591a6dab91666d9f68babc5c95e1629ea7c52a869eb445cb6e168ca3f4f1b631e3e8c9532b3438bb0c589b6528db26a53ac616162d527632ff))
(br 158 (k 5 7 0x4ad192ab134c445d378990b59e9e2d6622a6a6a168bc4e92d5) (br 110 (k 6 12 0x46489a2e8cb54a922654a92c5186949f6839fe888c2b1d172a6275559434ebeadea9d344af0ebeca4aca8645a571789899922b330e7612661c4d5e34ec3aab13226a3a76a1c65ff35) (br 166 (br 97 (k 0 0 0x0) (br 86 (k 3 7 0x4658ea9a53134ec9d) (br 106 (br 139 (k 4 7 0x2177354cd32cc31d676d96669c4c859a731) (k 6 15 0x2e53b3fc9b89aa926898f4f4ad774de67134c45b91a36e6b2f12b3453589ca4a49b29985cb6e6a959662171363c7c5c8899ff6d2e6f63f8ff6c98f19)) (k 5 11 0x18e5c8c72e5534a4da54d7d46529ba91129450b3e694a53b132de94d6456572a9cec44e52af)))) (k 8 15 0x644654655a468c750d55be91145d5931d3a4aea62ab7d94c4c6369e44d8d9d88dac91f4452fb6ae4599765cabc5993e5b8df86d9da53134bcb11726ce9430d726ca1ca14e86393e59c4d0b1555862717be84f9671347eda17d5b4eb1345d1f56ad48ba621b4d12262b6a997c799d92f7fa92accd489a568ca165562f7d4682fa8d9aae4af3fd31b286d9b549344142949671f5c95e4ed2933e267f8b322cc73ecd6da22e4ed174a66a25335b6c4c95a3285bfd3ad5))))))
(br 108
(br 186
(k 6 13 0x2228c9aaaaa9a9eae5171198fa2ec31439aa3288ab2a4a0aaac4caacc4186acc4e6aa4a6282aaaff22e959a23456e53d47536168c8beabeb8d3d5951e6b1d)
(br 216 (k 6 10 0x2a6aacd4aac7525232aaae283cf49ed853152456aaa6295582a4a5363a44cff4c51d4287fcd5114c53d494aac74da22282c4c52b0cb93fcaac753b81) (br 222 (br 192 (br 164 (k 2 2 0x4f54d) (k 6 15 0x1314f51dccb6c9f1b6b354d174acaaac38523a98a7b7127a92a32d124a46a7a8ca5427b595b56151d4db9aa653553be92f475253feaa5863335)) (k 6 12 0x1614eee6becd49aa0f5527aaac65251474deb29eaab1d22f315245666a46507aaa4a5648cd563a98a9393)) (br 228 (br 90 (k 3 5 0xab30c47e6a3898ab3) (k 7 15 0x13d555354152526aaaa0a92e4c5663a88a3214282a6b594657992919496aa3767a98a926d27ab0a62a4a6a2b3254648cd55315253d368f49a94a8295a62a4a5554d8e86eafa82aab35465314f4a6aab1d0e2859f683a572536e04496da5563a6e8b94767a446622e5134c4ff29aaac770285)) (br 192 (k 7 13 0x13525555414a52b4c5494aaa9b1d135898a52b5727fa62928b34ad172ab358ea14374d55f5199aa3a4d51d4660a4bd4d41eaa4d67a4d4c542d3d3ed074ae4a6d059cd5552ab058988cc1525295862b53d5c9fe20b4d4f5558e8a53fcc32e52e9d15661889a3f3531566b5) (k 7 15 0x22f354151122e83cf53127aaaa62c2ace8bc752515f5f66a8c87dd65195e64a232a7a87133ed079e95b49507aa919496c2a4dec2869ab0ab5c76b288af28c9195e64a1666ec4c8fc750749468a6b19aa91d496624d525b0a9393))))))
(br 198
(br 186 (k 7 15 0xb9d2456d3626618b6c4d2b57d297fab33529e7fd5531179465599aaa688a52aa8acc469a2b3175554f59d6d98c14aaa32dd04a95f9a9a2d58995a6ea633d252aaa7a98c94a7a6294ac2614beb36b5abe9bcad174d6b25c5a94ad1717e9b1d) (br 142 (k 5 10 0x30a828b8ed687594d56d2ef5f4c464cd317e2e49656b8d353b) (br 146 (k 3 6 0x1196a4a7ca5793fd31) (br 130 (k 6 12 0x5647f8a6de52fa7aa65355341d0b45eb33555426f596a6273d16d5554f54af33129eb6a6aaac64a99b729) (br 110 (k 3 5 0x989873d5b555) (k 6 15 0x445172768c971a7ad6acaa6afcd49adb4a522e1f4b98ca7b550b9a76b5cd62644e168fa534d2b42b2549731341d1747d119a935265118cb1531))))))
(br 204
(br 186 (br 142 (k 6 15 0x11964571a7afab5abf354dd2929e9ba2e6dcc48295fb8b0a95a6e7062e9ad64306afcaeb2b3ac29ad1c18f674c4db4d69eb0cf45c5855ed1f3fdb623f675c4ff6891916bd0d0e2f55) (br 158 (k 4 10 0x4bc56d6d57d616aaaa5696d6ec4d31) (br 146 (k 3 6 0xac992ff2e4b6d3d31) (k 6 15 0x2c285a9215fbeada6eae31341d1fa78b9ac8a4c4d074150b7fcd457d479aaa6a49ab2928f311bb55)))) (k 7 15 0x1131fe89b56da5296d5a955294bbb16fa47d19568ff2ab132fdbb354c445cfb5549d93b196a95a6ecf4a9a8e9aab2565539e931aac1414b5935535585555b5726193536e76585557fa632517d20b3d616b2b5a629aada4a531afa7626b852deafb2632d8f57e6b2f22f43496aa161374acddecefb3fc686b2b6a632b4d68f1d))
(br 216
(k 8 15 0x171345354a54913d1751d6aa4a4a95a629298289ab2482ca519525bbd526a9895a466aa29b314d5554652982894d35554c64a5b55b525556e8a9aab05465252e5499e94d4d53d5563a6d262aa94a928a9265194a60a2530556905294ad4967a2534d5553d6e9175c5354f5558ea146ea568b894af28ccd5495553d41626529724a549555fe624aab25194a63a9d24a1ab3537494c15551aa5295b3d899293752561894b55255c9054a555495fe155354dda6a7b171aa6ea532b29a6e95b499892951cc4a537129a9ecacaaa9b17192a3cd63b75)
(br 222
(br 186 (br 164 (k 4 8 0x252649ba8ccd53d4c555) (k 7 15 0x16729a88c5d531ba565615363aaaa7b7113d554c5464db8504cd65675563a8caa68895554e7a4769a6289ecad5392a5426f595bd6b2fab9d3d675345cd563a889555b6325655592a7ad1113beadaa6a3a475924f54d3251d5c7128294d32553ac9535365223aca9ba82d3cd3b2a8bcf63335)) (k 7 15 0x1554c5615b4aca7a4169aaa9b44de7a564c9aadc45353158489cf58527a8edc5b64754d4c62e5353d95aa6951598e9721ab5941537554b99e9558c8b3d652b6a51992b444743556ba6a7a6ea3b731255aedea99ff05ac8beae71218657b74b54759224b555dd3d5b56150d4717261d3e3259d714ed474155954d4d94cd433ab5555193766a9ea6349))
(br 228
(br 186 (br 142 (k 6 15 0x1594a5554f4a1a9ea6adac8a6eaaac29e97d556e2db2da94a8ea1a629e9b76714f47d3751eb294a626469a9ecac50eb2a6c5ca7abeaca8f35) (k 6 11 0x113beada6457da694d6acd4a495230c54bfe6add5545657d9a96d8caaa94869c5e63050fa5854f2325ca536d56a63250afac2aab54ad899ba928aab56633d)) (br 90 (k 5 11 0x9ab1c951299aacc9ecad531434ee3a9ea6a8faa682c5c494a5226b2d4af24f56d5cb44aaa6349) (br 66 (k 6 11 0x4d5194c49aa3355294469a24ac9445c8da6c1492a624c60aad22698a0a5295a92cf49aa2e45d3529d2b5f93dc78d552c74245838b9a27fa56dd) (k 7 15 0x9e8ba7fa624c529a694d5c5358eb543ec949511992ab450d3b8ea4ac54144d592416529ea32a4b7464452df5199a89594a8fa33354c6da2267fa0e8bcd46ac66aa5b4bca62aaab2a59285355992a277d285193255a5b57d55559111bcb124d50b44d17446b24cd360a233059e9494c53d555ba12baca6b475346e94a69d563a6d))))
(br 186
(br 142 (br 154 (k 4 8 0xb7c657123264d853d57ca1d6547) (k 7 15 0x9bafb592a454a9ba96252914faca9aaaa8e8f991556e2db1524a90b166ff15285e0ee2c70b8a634f5867a684a75b6aa899198fd9c342b8b0aafd3d1f4dd47aca5259d1f53e621ab5960529644dd3269a9ecac48943aa9293269a0c23b8bf43536b317)) (br 158 (k 4 13 0x2c2b99f69bd2519556265cb54dd49445dab31) (br 146 (k 6 11 0x7f94a61a7456529325fe5cab434535aca876d585550bed655a4e9115ca3258519b6d3c36ee2ceadb31) (br 170 (k 3 6 0x252a4c4d1f464dd) (k 7 15 0x11747c3569a29a36c4d17af8d54e9925356d627228c8a49496a94b1330c89b1294bfefa44cff5699d292624c9a79ff7d5acd464986287132a4ff5666aa494998a32dd2f244cff16f89a2ea9d666a1895e69aacc5e6251d5394831cc39ad3e3305)))))
(br 90
(br 164 (k 4 10 0x26b1326a6eb371747d293ed3755531) (k 7 15 0x2acd317261a263fe6ac726a699f695159624b94a66ab354c6ea3a98a7b2b0e2d65558e9aa82a229aa62d49354c57264a5317089a573d1aa52c95111353c8e6b22ab1d495a924b11449555b5114f572d1))
(br 78 (br 105 (k 5 9 0x414659294890f1d159625299aa92a9bfca49b650b0cb9) (br 75 (k 5 11 0x26a3495a62a0b1321c95aa62ccab9aaaaa490eff0fb8ea9e7f9a253a9482a3a6eb0cb9) (br 225 (k 6 12 0x2265c8a3b14c952987352b44d62661b744ddaa5697252cf49a922529ff050ad5c98641d057fc94afa76a6a8f1d) (k 6 15 0x23294a448726a8ca929e93d55549da949b995a4a60b1320b4f20a4a63b3b1b695aa6475299aa92ff29264a944151d2966a4ad498c91a5bb0c4d58a9e95ab9)))) (br 66 (k 7 14 0x13182a534d554a526a82935aa94a8d26a98a32aab145c92a52c949aa624d519aa94a929f48c9794c4b94664aad2aa9b9134c60a5295a92cf456555535b6b88a58b8a59595f4ed5551cff9ac7498a324ae3aaaa7add) (br 54 (k 7 15 0x1350589e6fa5089ad65a95e54a8cc948ea0f551539e8a5aaa6a34c63c2c7faa735ac8a9d493556555495312b6f24756d2b63254d5947653050afaa76d5266aaca6241d1f45d254c6aa82889cd50b45d054a482c94d1a68b3344bf3ed118eb54322beb13351fe9db525cc9529a690549662a493549519aa8bea333555525ce92949492a57315549aa6349b69254655ac523250edaa4a628ea7a50eaadd) (k 6 14 0x4dd1126b199e93142d1f4a69a345358eb555511a3ec949526a32250d65294664aad1715b5314ed558ea4ac527a94a3b05094a327389a923ed5e4d555415864a505525fedd))))))))))))))))))))))
  · exact (br 93
(br 92
(k 8 14 0x28ca548cd311a4381cae3171147d529460f63f9355d1f48d47428c722c9b5329507d4986d92a2e518874a842a1c975389ed540a4fa42a7b19415321bc99aba92a2e3b84d3ea5c3e906af10e4ba541dc9592a4d1ab323e8b83e8d74d4155d06f418fe5f8d68d2333d4c846afd4313249b5d5e4942347abaa65664946ca631707fa6a7a995291942d46db0e6838fe244a53786d57426a353d475320f2b31dd0748e2e117368f28d079468b48fa568bd353d928a54f54e9f)
(br 107
(br 153 (k 6 15 0x26449eb2cc90794a929ca7b5516153d074f6aa290989a579525294e6abb924e9ea3a5129a254995ea7a650a6474295fa0e1a5499eda428d69a6aba2e9295a63a9e9e4aaa7a9a94b19) (k 7 12 0x12659c9d1f2f247d2f45d0645d463fd351c5673b1fe97a4e2dd9358d5749e168bd4c14c9317eb385d2c255172ce1693d0c42d1fa79434dc3ec7d07ae91f4bc97a3e9fa16ff41e4a2bc99294a38bb6c1955e7f8bd25593a79074f59353d3223ad6d3cb35394f12a59a9c99bc95d4c62f23))
(br 89 (br 127 (br 142 (k 3 4 0x24f2b2e65fa5733) (br 62 (k 5 8 0x1451325195e4b94c234f629a5f2b26b072aa9a8d629f3ec492f19) (k 6 15 0x494a710b4d5741a532534bd0bf0bd07164d29d928c5ae94f59064a69795753253aaa412baaaa4a0ce5421c692757d1b532a684aa346d22eba2fa8d5749d9294f452baa697b31))) (k 7 11 0x5d24c8b90469a17452772b0713150a4a8ae8ee5f5bd171bd2f3ec744d49bb5295c9cfa085494fb27ca89ac8c2febb2741eb220e9590c3ee5495316622865fc2d2f4ac24e170749e8a13e53a149524e9ea663aaf)) (br 95 (br 142 (k 4 7 0x1593647f4d4aac9d0b1b24c8f2c5) (k 7 15 0x9a8a326695a469f93d7493a1662843a7c6946bfca290b4ec46ccd2324717ae832a35b636c5aaf11aa284aa35febe87b8d18d92a2e37a949d8d64cd2b48d0b21e6218a9aa329f29ca37f81ae464b18a239b68d578a51ed341266dd155e2f8da3488bd357d6246b52a4e4d07725522958a70d248869464e28b36c48a55fe36c9952a744c54a1355f3d)) (k 8 14 0x65083a646f4f9166b20e8ea9a5317c22e4e8ba0e770be3bc7c2bc8e90e55a449d2163fa3262a9516264a54f452a744c8db1d4f8ff10e5192e7d0e21ccc43ec743fa32991fe9d5ea9c52a4615f2b0fe57a9d1613aa5475b61f4992757a831fe4c846abc9f266ba0ee99a46958d698a94af3fe9a2663a4e89a92439264a9a56299531f51d999354764651bfc919231ccfa2ea7a8ea9427dfe8e8729494a9123a528fa36abd4e95)))))
(br 105
(br 92 (k 7 13 0x1ec8faac358fa9d84b8ea7d45d424ec378f74b2268fc9c975187f0b63fa4c3f906a34ca548ba162d491a643ea9d1e379470bea74ce7e2c295a0f5d14b3ba568cd363e5748cce4977facc2845193cfa3fe4a8b8de4c83228c562ac872448f26493398ab26485a2ea1a468fa8c4cace961944c8de49a345d4f672db) (br 83 (k 7 15 0x1a47d174a7a3e6788f47ccf1fc9fae83219e47e7d87158afa9e67a3e731a49ab0e25992872783ed74aeaaf4d0f74a27b4f47ccf13a48a7e9611e8b1fd1f33c9f2ce731313e9f867a2c438be125229527eb31e8479f45596928cfa20d2c9f8fa4b1543ee945f1666927907296458ee4fe1d1711e3793e67d5c7f4fc478de3f93e0ee9144d9e9ff245752a5993fb71664fe94e622c912552f1d) (br 89 (br 127 (k 6 14 0x1acc51bc9ccccb52c64ba7293a7e49d9b58e3e9b9b6174b527c974e6669194c27856398431ac6e6dc8fd8e7263a7e48e4e4b9dc8989910e95ae93336d2f072729392e42e4b19) (k 6 15 0x1332ea5664a1d3f938e65f0b52f93c8e9bc1f48b2d5338ea3c588ea95a7d1f0ee1dd5f22cb521d334785ad1d1721d334f864d4db09f63f13)) (br 80 (br 127 (k 5 9 0x41c53ed68f93383a9b4b23e466269bce44d60e8fa5d27) (br 137 (k 6 15 0xb5264ae93a9ea0ea6d141909f47ce73107f27ce61ce971d2664592c479926d93e45ce65509f4596a9997c678e6690fe4e5274ad079987741e2e1956a910b72ae9e3f8b720cab65e3e7d) (k 6 9 0xd2bd1f44893d9b8bd4f6563ea3f2724683a6e5a9378b8a1a7a8f20e6616a934c82fcaca5c1c838e6831073f1fcfb1d))) (k 4 5 0xfb134749926224cfa2ea9ab1)))))
(br 109
(br 75
(k 6 10 0xaf68a168f3fc479063bcac7fc1c47a1695a0e7fb148b9a24ad337f8ff45d5eb318a9aa3251c62ccc6b1fe462bb4348ca79174b49492cfe0e4cd632bd4b5a4a594f99cf616d7)
(br 99
(br 95 (k 5 9 0x899fe4d5748994a9d13345c9d2aca5629339aa171d) (k 6 15 0x9ba2e4de66530ec47508e218a8b3595d1ff930fe17dbcfb13049a862635c7c7f89922e267714f47c9f89a3a8314a17a4ea86264cd1722c7d8e8994755e8f))
(br 81
(k 6 11 0x1390a68c9161fd195ca3d3747c7fa3e7708314e168fb4485a3e8e9fe4e962b32bab79fe1cd395763e4d696d7)
(br 87 (br 165 (k 5 15 0x50c7342c5cc3b1274385b5d3f0d136616b32fd3b29ea1ccd370ff2f1aea1967234ac5fa56ff) (k 8 14 0x1673f2347d2f51d09e178a1479a244c68af3234cd7e44d2f45dae21457365664757d10a7d13265d0a8bcf4bd0c868a3c6b35cbf2cc565fcb31666b14259a3c359a34f29e9f9338ba5ed71febf39dbc45dae235665fa5611e59a34bd4747d428b329ed393e91ccd43246a1e1c6b97e59d8c0e10a7d2f4321668d474bd158abc2d3554489add431236b9665fdec5ba86499636327d74265195c88ba7e99a47199e89ec2cffaf9133f83aa3c93216862cc8536898afc4ca3cb34697b39)) (br 69 (k 5 11 0x3fd0b48c464d189a465596e9b89ec4c3990a9ec7458a6eff5f89f6bccc5093a4cd234f9574b) (br 153 (br 57 (br 85 (k 4 7 0xb94c4664479aa33134bc5fa5f17) (br 89 (k 5 8 0xd6a11f489a348f2c43a962629b2992768e9ae9d) (k 6 15 0x3785929a849d2c446a6a479ae2aa82aa2afa6b4d5749d8f8ff466560fe9c94d192662635ccba3e469f0ff44d7e9308d4753e44d2b47d4a5893ab7))) (k 4 7 0x27c8723c932ac44c1947e7291afd4b)) (k 4 8 0x29a4ea7a8ea46bf2dc9f)))))))
(br 133
(br 89
(br 92 (k 6 10 0x2648f57d3d4fc4682315cd9a593d2346d9c93d42abc056af23d3f9e92b4f63b272567f8b7236fa4cca745e9a2c33341d178ea7a9727aa3) (br 107 (k 6 9 0xaf9fe8fa5c51ebe41c977f97f331a23789e8f97f2715948d321d52a508ae55d7f50cd7a87335387d25526af) (br 127 (k 7 14 0x51d314e49d634bd2669592b9f9334292e9c96f98d3499a6375262acd94a8a769ca622e691ad33331d57a6d7444c59ea72b63aae9f9732724ccc51f5256193d142334d5c6b22d4a74668a98cd4ca93fb4afe519454fcc95264f1d) (br 87 (k 7 15 0x4c4654aa52529a284cad2b5326633d276bbb52ac93d988a5a7f3da29461273d27aaecacd1939f42d533344bfa596f3449e614c5256ba4acbf4f50a4b97352499cae4f1d12a4ca724764e12d27429b45a85a9f45356bb9a7e83b06a1d14a6c4c3ecec95cc4ea1f53162a343d91a0aae24c896d0898d1efa91a6abd) (k 6 9 0x2565fd74358ea8d08fafa7e5fa6b3d2f4b9a0e28d27bf8be24e5f21ebe2672b41e7e5fc746394645a564cc9ec9ebe41ede8f97f13)))))
(br 69 (br 107 (k 6 11 0x2ae3d92624d2e5f99f4b2dc58e8e9da2e44c93a5abcae97a5a553a6a3a9a94b4e67b330b733da24f4ca18c935f8b7299355162727) (k 8 15 0xcf2dc5595e8c93a256af294ff475a28f1fe95d9d7323a2aca350ae6b3a0cb3af23fc8cabc9328cab50c4c0fea15792e5b99f0715d1b468c749d4788fb3ae62f847ae6af418a2abc9d1571d4c60e1692354ba6a4e236ba8eabc4755e93adc4793ac789b1444cff1073e8da5eabc7f95e3fcceba429934ba7e17aaf514ff4c4578ff7313d2f55eabc4e72226af2473f28f4a3446514a7f94c32a7b1315e298febfdcc414cfaca9307a5a9c4e6964d51d9998e938ff2627fa352712a62ace9d33a4a98a4fc9e93c75224cd274fcbe2154b4f49898a26c741fc85509312458a8d24e6d5787fc4d331bc83a4d0ebf)) (br 73 (br 99 (k 5 6 0x15e6b18b1f232509a28f27aae9223fd3a2d63abf) (k 7 15 0xde7fa7ea72ac559fc670cf2713995a7e46abc9fa8cab93931f4b2355e9f93f55cfe44cbf47e4e4f0a72ac7f4fc6799a4e2650514ed14fd462555e5908d5793a509461fe9f9cc4f2bd4e2bd272fcd729ca36898c28caf5393f2bca349c6bc1451a4f1d689b497)) (br 65 (k 5 13 0x34468abc17f6f278b3aa68ba7ed1284a747ce629d7a9ca8c97) (k 7 15 0x47cbf0739994f47d131ce4e21c8f5789d2658ed114253af4b3a3e19e579ae2612e8c9f4b52649d2267f92257a5425539a7a326d15ed15391f29d7214e5314f53a338b14e6b50c32a331347d4223d1f638912349d13a414d95c98b44d5e52a54529224eb1d7ea3)))))
(br 85
(br 137 (k 8 15 0x68cd5434645f92626a62dbda21ad3e5eabc344fe214e25f9660fb3550d8a15e8fb44a12cd6e345178cb1caf85eafa8d2e4a39a9438e91757e9a23c7a5850729a8edac4f96b8b29b3b17ea191e3db785557d9aabea19cc518645aa9e2b286af96a3dae8ac94a51973351559ad353d9cccc1fd16579592b2235b25cdad072aaa7ce66a10e528fa8b1a2af31d8a1acd94c45091e912f4a7a1d2c556ba2e4b3be97a172689665ed1e7a57445df53d2f66a27b6b514a2a63352962f27) (k 6 13 0x47d2f4d44b60c931318fa0e93ae493c7452a66494b51f533125a3d749d0b921c5dae93b052f450cb3a3a673d0bf23d26218b350e8e64c8f2dcc55ad439999f1d9394b2628ea5caf4ce0f2b))
(br 81
(br 137 (br 165 (k 6 11 0x5bd7f1dd4f27ccf344a68d1a193b124a12acd433ed6bfa7234477a19fc59a868d1895c67ac293345efa4a555aea8a4ce6b27) (k 7 15 0x8cccd571a2c727a9ac9cbeaae4f4a6d5ef6c9b4a2877b2fab5cd6ba0f42b1cd199996b1fc8d2d651f7719b784e97aaea8a9917ab51f64e4cc99b4aaf2f76f1af27cd9ec4d6d60fa7b4ce3209f31e8ea9a6b6b93e2c1566a2667b4e6324696c1e89e5ec3d15e4f5b8a3d1559296322c5351a36b93827cd42c68ea9a529ac9f168b1399a8fe468bd1b5454f6322dc9ec66ae4d49aad339466673b)) (br 145 (br 165 (k 5 8 0x13153c5fa86599af3517f4bdae4f69e2ce87270776b97e7f057a2c955f9a2a19668d) (br 69 (k 5 8 0x3fc46a443e91a8c96eaf1fe98ce4474913fd7e59c9ca5) (br 157 (br 158 (k 4 5 0x18d57dbd5d1aebfa8727) (k 6 15 0x18d8caf6a8a876f2c4488ca2746a2752a3ecd417eafb794d2f67fa517aa191a5aa5c9ace446551a6d9453e6aa8a875d49c5ba862ff6150d3793a6b1d)) (k 6 9 0x97b1ab2d72668bc9c99c744ca6aa6bfc8eac6465fea786b50c234d6b323e4e24eff2e4a51d94d2f51733c976b11d4c4d73fcf65b)))) (k 5 12 0x11906b11cd74dd5e4f91e50e5e35d7f2747c24f3b29916ff)))
(br 89 (br 137 (br 99 (k 3 3 0x8b52c8ca4f2b) (k 7 15 0xbf23e4f4bf465573d87bc593561d199d8bf47e9657d874653d9586bafd6f2328f3fd1618a9aa864f632732d85f27cbf47ccf3320e4f66a3889350d3546846cacbf3458a2f48d27a5ece48569632af16b4d4b54cc5fc5cf627aa3a6694a6a8b9ed5e47cbf97e68abe964d4af23c4eafd16154bd5665727)) (br 149 (k 7 15 0x516bb052f53d13d57cbd17b0517b2144322cc5a38d73b93a9a91abc27485695395758e12f454e5319f8ae92f4d2bf254e666276a3a7e7d2344eebb45159516bb0524a3e93b41571a2a749296ebd93bfc4f5325aa522eaa1c9cc52deba64d5d15f3e9374fdff27b586bd5f578fa545377fc9e671d11d23f3355c6cd2d2e31411a35195795f2bb3b3fc236bb051a2b598b1d28e9dcf64eb9) (br 157 (k 7 13 0x359e57db796f25d392d935b1abd4b4fc26eaf23cbf2febdd0e7ab2a6b270713148d579fe8b25e5b88ccd42f9aeb795e5fa5f271af57ad6cf97e9fc8c5be9a92a6a2be73aea4e4bbfee626a9ec8d2fb39615ccb919cd749e3f33) (br 161 (k 5 9 0x4cc4f55e47e674b31c0978ed2d3131e466b96c4c4aea972731e468ba3e7b) (br 165 (k 5 9 0x4742f65e9bb7eafc9d0747c4d63a5ca4e49daf23) (k 7 15 0x4747fccc464bf99c9d1f0bf4de4e7f8ff4c60e15f27132a6bfe468b0af55e469fa3e4ce4e1feaba5f275bd3924e25dff2345d8c8e893938a77f9275c95f13e5789697a6e8fc9c29c9d3998e45bfc4595e9bacf1d15eb9999332e4af31cb608b9bc9c15e5f1bd2f4dcbf93863dcdfeb39278fa0f3335dac08b4d60e8fccdfe6b97353)))))) (k 7 15 0x11a62afc2fc9f62a9c5f8e23e9ae53821c993e89a369e4b5465a20e6429e5192352a4fabc539ae5b95e338fe15ec51fd3511a3fd2d164ac1915e338ff4b4f8b727f6e4d53d9cccc5ad1634a9cb147146656695b362447cd543a5b1c5765252d2b33efa1a2a7dcc5535ccf4a67a22e461ee6b27))))))))
  · exact (br 78
(br 99
(br 97 (k 4 5 0x8f9ff2b1428cbec95a32b3) (k 7 15 0xc6cb2568fc2ca334c658b1b2cbf2ce16133592d5638f9197d92b3ee9e1329296acb1324196665cad0b0a35bbee4eb90990b445ac8b334c516568fc2c94becbd93a44ab9421dca90eec55c92b42d0f1d09ca4b3349d1f54ca37d8fb659a632cd359a3224a97a72b310c9ccce56ff16a4598a8e9fe5f9720ee358e2cb36c6597f0b49946a5))
(br 105 (br 92 (k 6 12 0x7b4eccb2ec67d338f856399079c877a5976db14e61aa41746f5a91f3fcbb4c9b65c56eb30ba438f61742d1244d2a4594a5260ee455b9714a4ea95) (k 7 15 0x4f91ecb25423cb759a44aa96162907599971d13f13fb0a9e53e4b4b58e4e26a4994f4b32cbba195f53e7628c9ad0cb728acb5d4a9d34ac959a9c963e10e49d2d632ed43838932c6a7e549cd6494a76a5a725da451d2c34523e92c9e16d727e07759c954f14d92c7e766d91f254c5a58b323c59c7d4f99bfca5a869d91f144752a54ec3)) (br 107 (k 7 14 0x14b2ec5852547d4f1c64e3f98a13f274bd17a1b2c27d46418ab94236c9d17619665dceca19768fa7e9da6e1fcc57f8a1a8cbb8bb6c12b5752d46232a39f9194fd2e22c418e69f28697a4a58a545baf64e314b75dbeca792624cb3a588b29c9ac5cfb1bcbf5d82ce4a7dd857347c49d3e4f0b) (br 109 (br 97 (k 4 6 0x25ca3197332567f946b92ecb3) (k 7 15 0x65549511fd35ac98a1175920b2a2a535a2a3a2cc971fca32a8bf32d0eff30a628c52cdfe9122e8588397f1711a3198a7fa7725216995d892afcb71973352cfe03b0b13ba19fcb74d546b91965fa9e99a4a0e73325ca37d916a5)) (br 72 (k 0 0 0x0) (k 8 15 0x52972fb2e24996eb30a2994ba514b52592614e9f2f48b464991f6a2aa4d688b264aaaa471be96b27528a51363a04324c63229f6174bb4ca7c4cacc7d94aa95c84ae4e5dd8c5d8fe93d4c14b4b459525da4cb314f9daa64b53549e96a37fb2c519452e52a369424ccfb12f275991625c7f28c3f9128b232839164f164939168b98c3f946839166d26645867939feb3127c2907aaaa596c31f6565664748ea4ea50fb4945da653e59952b93fd96c5))))))
(br 94
(br 99
(k 4 7 0x9c8c33fe326b1fc7fa628e91952b2c8c93295)
(br 85
(br 80 (k 2 3 0xa532cc3) (br 83 (k 3 4 0x474a512ed1266cb) (k 7 15 0x2d44792e51b0d1d186518b569bfca5035bfcc3348828e899bfc1742534b0caf65441cd36d116579862d107b69f63eeaa26c75124756a3ec1c43d1ed1215cd236a3c831ad1948825cd2d90db1952b44224cb93a3a19669a25fe116896190a589b2b3)))
(br 127
(k 7 15 0x15f3330c61bec2c2bfc7d0720f2fa581ff26b4ced3193969684a54c54b5d8a3263272edf628e98a72a5c9ca5aee56cb13328cbb599a265b6c3ed76519b6d913b2dd769f8b77d8619fc71a5b5c6585dace769fa9e32e3e8382a596891fc6b4792a12e5dced074fdae09f448ff3b689b62d6a796acb254d1a5a66d3)
(br 148
(k 7 15 0x5b458596599775909f2c4a7349424c86da64aa2092a34cb32ed3736cfb41eb2d70a1c2cbb36cfb6b85d9f6d79da447d8fb41cb342dae678fb6dabcb69394dd334ad1f41cd3ac9b64cd079ab0c99a765b9374cd3b2dcdb7da5e95a0e36e171d)
(br 155
(k 7 14 0x4ed27474a51169da562bca52ddf6d12845da56cf143618b77db5c509a26bb6c678db3edae689522d1465d9666d9ae344d7bb99e35e62838ec6c9a2508db6b9245399e509ae285463656628db68f1a25090e16efb6b9b665)
(br 169
(br 50 (k 4 7 0x364bb36d3f143274c47d9766d94ad7) (br 43 (k 5 10 0x17698a9434e3e7da0ec30208ee5da95964a8c359943272b29aa8e6d8d329d1ed7) (br 36 (k 5 9 0x68942690e76d0b361d646592a68d3caca6a6dcec50a444f97645d2f59962d7) (br 29 (k 5 8 0x11f45d072ef2715961cec939b669cc4135964a97653942a524e69976d7) (k 8 15 0x9ce549ca6b595b4509935a597272c34f06f5658649e6a6dcec2facb36cd36187341f333108f1c425134bb6594e4a942a50cf225a250a44a58fe8ba4e699434bd170914c68e9ac2cfb36ce6d70aa98891294c38c85235ca56c952110551b4891a531618b3488a349d4a49cd36b8cb2ec3eeda34ab267ad2c31a693cc468942912fa7da169a8d3a39b6d70cb688e25392a50a94e61f0cb3664e28cb161839a84952c5ae464d9529522d)))))
(br 190 (k 5 8 0x1aed4a2493c64d141c979a69594b8592b3ecb35a57793a0f61) (br 197 (k 5 10 0xa918699a24531946c9a934af24cab2b4b4519187070a334d27c98a334d27bb8b330e0e296d361) (br 204 (k 5 9 0x59996d4a24aaad2acb4461c1d1913b4bd4b4d6da5dd1f41eb22548552a3b61) (k 7 15 0xd92c4a14e4a92442949f28d25689ae598a54c5964a8b430da26b9b6599964914e6790e6b9b635d96651a61354394b271f6c322ed7117acc772649c58acc59beca735eee31e6da8e694e5196e4b1b48c383d84979075a6969a9432cccb30cfb47d174bd271b733b7ed45999642e666194393957495437d9438fa5e30e0e1599da5696a729ae4c959a693ddc96a7297da495c1ec3a7))))))))))
(br 70
(br 101
(br 127
(k 6 12 0x186670849f08b9d9f630c8b27ca9a5a8c51a0f57039916b39daa647d31a5a5615c52d31b6a658b3173a8ec9c4ed5352d3222cb3b5859cee4a4bdf6bb0bb1fc5cb153153e76535258fa0ed3)
(br 97
(br 147 (k 5 8 0xa52a517126b319e3fa2c22c7f2a4d18f99f9d2531d) (k 6 15 0x24d6d47c7b4ad5733c52cd18f8d647d17a9b16b79561dd2b478ce94ccc8f9fc8b9b654a8c67a528b))
(br 82 (k 5 9 0xd12a4db1269f0e655893315728eccc54a8c344792a6db271173ed523693ebb232548f28b) (br 142 (k 5 8 0x4a459a764bd2b45e665d87f214494eca1938a9125a6b9) (br 92 (br 147 (k 5 8 0x2fcb0aae5867650974929429319f3509fac925124a1498d12d66b6d) (br 105 (k 4 7 0x7f23d564cb4447acc49976a9) (br 93 (k 3 5 0x8727643a7c9daa477) (k 6 15 0x5324c49aa47727c95acc4c895a5d662296f6d8ee24d3e54893158b327c6e11e5f93f6f664862a49f1acb627ca133ccc6893e3b8d12a49f1de667f)))) (k 4 5 0x2c2a2d644a6db352b2cead65d))))))
(br 105
(br 89 (k 6 10 0x14305f2790749cde41d1e3452541c4d2d63eb90b9515299f91e4fc742fa3e4fa442ee764ed1d9389db448b2d451d313c857258fa0e2ed895ad074e666ff) (br 98 (k 5 9 0x23e58bfc910994a92e47d5623eab1ac8323c9124db6b9) (k 7 15 0x8f4751f1465488f55b0c276999525bd35258f8b52de0eff1075593241849e3e83aac831568f24eb711e930b74ee3e95a0e97689173187b1769902a9ff254eeba8e90eb54a81ce3eab20c912ecb724db60d3315543399b4ce86c9afe6e4cfa69071f14f224de68a3d52b9)))
(br 103 (k 6 12 0x972bc4194a4395ea58e68b15e9317ea310637a5645aec2a4a36884a952bb25d72c30972ed4a8e8971524faed722ed865ac7329427d729330d5efb) (br 88 (k 0 0 0x0) (br 109 (br 87 (k 7 13 0x1cc99a4c3685f3a82f17cfea11c4559725492e89137398732a5123f8ea45d2b3fc39bec995ca3c1ec5315f7dcad7f50d729b87b5fca37f82324d1e3fcfb2b8ff23c7338acc10a54bfd375be66a7893153337d8fb95a16bf) (k 7 15 0x4dd4512247c744fc5341c8923d562ae55ccc8b509764e499272a12a465d1f99a56a9ac649aed7e0f62dad69c91f3325d662cc8f51bfc26e7f9e519628e24184bb451e3ed3946469509192a4bb5fa9428d4241892a8c992dca147966c30ab39aa6418a6a19262653e5b87fce4a913955df68ba3e73999171bc9930c8b93261a848f98699a567fcec5754dac9869d8b37fc9576b9)) (br 104 (k 7 14 0x55c9c7b55c4b8c3459461cca94752725cae9524ba4ec355ccc8f93747d17619fe83d2c8cace26651a4f1f45d873b12e529521fe8fccc8b24b27558ff4f861ccd575b97e23a4bccd4b16db094724e4b2727ea5a4e8b59cac499162c28fc9c39a8693a5f33559334b93e12641c9c8b5b84bc9c348e68b598a5519572baaba865865f2728d86fb2c2ab8912a63a464a95285597e7f23aabc9d730b) (k 7 15 0x14a438ff5fa7c2fd07578bf2bd0b2f8d243a3a2ad4a3b9068b1465d8aa4394a9515e2d5fe1454a42e3ac5049d2a31abd263d96e1f6af1f69f1f63ed3ea14ec49d3b4ac5c6f5d8b55585d96f332d4eeb9093ad499a4e57976a14a916c3)))))))
(br 142
(br 90
(br 98 (k 5 9 0x4cd3b2525c93263bec50e525c98f0b25223cb35c98e7fb4c22c8f3c8e24caac22d074c532cb) (br 74 (k 5 7 0xc3172d309394ad219e395c974b286d3cad22c3592c9446998e99) (k 7 15 0x177584c7161546fa42ecaa2d2c3891214489168dba515e9f98e6993c3d21699dbca1a5e2e489b0c9c488e244a5cac8d132d56566c2143434cd3b4fe520ea448f252b447720e85a7d724cdfe545314fd2f5858f6d286b09326c91242cd35c96131e521e4a12148916f342eeb4d864e83a164ad31698b32b296a8ad127e860ab458aa5998e1d0f40a41ccca62b7d0c5be87614eedb9d)))
(br 82
(br 180 (k 0 0 0x0) (br 76 (k 6 14 0x18d1b6b2baaabb91a4c692d15527217136115968a4e639977d5145842e935a22fc5d638c56590b990a330d8e6b90b2dda24aae45db64a9) (k 7 15 0x13e639b269142791b627c7749cd23cae4a90c51e8aa38a8a0e8ba49cda5450b49cd24dc8f31c72514691b5b2127859a4955c8d4e84717246962552d1049c72509d4851e7721d4951e6e26a52734b9220f556c9551453a90ab91e732c49b955553b1)))
(br 98 (k 7 13 0x2e4a91ae43a54910b74c952551c4264d9598995c94e558b9549d45d9442bd266793e5085087a751e5725589135c664eab94c9342e46b93532265520f2455085496e6ba64a12a8a22e45ca644ca84ea2dc990b9266ba969d4510a2554a874509224b455344ea284d9288b4438964a94212b1a3fcaa1b6ff1435d0d97fe340d0f4e64a4ff6b9592b24cd740f55d4c942548f38d13254895725d) (br 58 (k 7 12 0x1615c49916153d8e6b99e4cd3f3fd0722db76d11659845db5b63518e6b99e6d934679b245d073fdb7551275cb125353268aa2b4863aa4ff0d326ae483ac36910bb09f683ca6ba42cc734c85b3e5a664d483b716e43ec3ef274bcca642d171d4932a91a263ca68a42cd333c54b44da95) (br 54 (k 5 7 0x1c4a91fe94db4349321d132350724c93468853b44a228729d890b276859fed734d3295) (br 46 (k 7 11 0x13f35cff33c3fd966c99e284b3639af6d0b9244d793aa22e4d7858fe4d0d77da866d8cb3fcc799d542cca95c9fe1f7294dc5da76859f6b93fdae1cc4fae59e41d2b3ec575464f952b926695cdcff68869cac3f99efb2cd8e95) (br 74 (k 6 13 0x152c321c9f24cc7256a3b3c7da76d718e67c2cbb14ed32ba29cb327cf203a1eca492c4ad22bb592c9441e89a4ec93c2dae134b969885a4d8e99) (k 7 15 0x10e679570b50cb0c9cb715d458453fe660a9388b25c9a5297d94f6d152639b2991425108ab0b2a2a4b329eda2a4c736532288f4539425b9320fb59a4c9133cb71b244a7c28a845a1447a350d71e6b26c8db5c8b9949291e4d928842284cf1c8d94c934a18c77d8d999907145b64cd4336c9b55))))))))
(br 150
(br 98 (k 7 13 0x2a4b1264d70b216472d0ae21d4a20f4f2b48ff548b0bfcd74ca9436dae9d9fe4a46d3c8b23fd896e463a9532912d22948b29caf5484d5e533310ea329ae16a2487a549d465168549d465244722d6525944a922988652687f98ebaade99a623d3aee41e8cad8ca532b9) (br 90 (k 7 13 0x1fed31294d5733f1a3331432ddf6838d7858af31c322bcc715dbc528cb254b342d325142d295b22db896a4914483a9124adc4b6a1698a6572516534b0891689948971265735d1a25599e6b996850c332cb3a1aa231a6a41c898596e97) (br 82 (br 84 (k 5 8 0xca4cafc831328f25434ae2b92da4c8fe9da8ad1) (k 6 15 0xb4ae545364d71a33b09a2548f29db227c5f6f25d10b1cb4bb909a995c5720d1494d2b8ae6d23c87fb65451e4993681cae45a7f1615c573350e64292e5dadc2690a0b49529c6d3cb1271)) (br 58 (k 5 10 0x1292a435d45b8ba23ee5234d914cae494972912166399f311b62cca95c94e6b99e85) (k 7 15 0x5c99e6b8b9688b32a4ab0ea4a692544c5454aac46b8c72a4b75c831d33310b2b94a8f47f95e6b8914a914989225c898abcd73fca19294ee16b94293453d314ed72224a77f8bb25dae166b935cff26863a64a94a43ecff948b2910fb94ba207ad32dd79073294cae44ccc52a5d0db31ca95c8cb7fa622e5ae0d9a2b5c872bc3ca444f932b8ae52a6519e7f9ae98868d14994c52a6d)))))
(br 166
(br 54
(k 7 15 0x548ca5b46516bfc7f9a5452446d9ae67abd310d99da624cca32bd1e0a9689b265cecc34c55615e51c64714d4a97f8baafb192a5390d1286336da2a9435cb6d167e2a4853fd45578ff4c4c336666519d4d32a6344a934dfea2a5435ea69895e2bd315581e54359295191764a9a6d92a5fec5)
(br 30 (k 6 10 0x214b1144690a95d92e4598e262ff16e2ed3254ae442d7248b1d2a5d087152852e9626509a17258935314a9d44192a539ae2154b2a5a24ad3b1af0b545431549aa5) (br 22 (k 6 15 0x15e5c92b5902421194176790a4d942944392c4690b3345fe285726b8d12ba68d6421624514a974312589350a750390876207210963192e49a172852a5a292a94464b94e4bbba959154255d4bac5) (br 98 (k 7 14 0x244997f9ae52a62264210e4a55ce345787f2be96166b94b8e69c9542647346539328921fc911d4795cdd4265fe6b95908439265735d1fe6387fa945535c6852a508ca4e532264a51e6b2b9172559ff31c6898e344a265592de5dbfd3135eea0a1266b24af42b935eba5d0a17f95e0ea9900d256b257532264212aaea5d5c8135337f9ae5ca64ba84ad14954a2e47f976621d) (br 74 (k 7 14 0x143544679864bd8f19232a31aebb2cc639b2689256bc2c98b4c244d7a28fb3443ed866ba9e4668ba17444652bae88a68d6468a32995c89935cd12ccd37f84fd654f1f745244959f669bfc7da958e5d065224852ed32288ea5894a1a6ff1ff4535c1c895d7445346b22ed32b91522aa8aa54c4ba1d) (br 58 (k 5 10 0x35ca73446c8d25c8554c9a24d494b6932dcb12288d74c6aa0d18cb729cd1561232b926a14d3) (br 50 (k 6 11 0x7fa64cf0975c90e489ae98974b12723449909ab7977194e68a548134b9264e64b952d12325d953b1ba9192e539264aaa5) (br 46 (k 7 15 0x16d1665d9966d92b99bfd4f172b6d146c9173b2442cd724d0cb7fa9e45d55311764bb5c5c89a2c8b9418e222cbb16e5da65422654e22dae0a134932c4a32208e36d2323f8e24d557621cc252154b2a5a2a5) (k 6 13 0xaa590c722cd185aa2a19a4344c734a8a516329c9c4289621735794b196a445e3285ce46b966d90a8bed6b346336da28af3fec21dcd113b6d98e3b966990ab85a32455ca14d3)))))))))
(br 190
(k 6 12 0x35cd324e8b2ae83a7cd11b208ecb4594b2edb6515a234552a52ae65a0eb08da4ad0750d61e6a4a24499564958d783ad624eb9245452bf592b38926686b09752b5d)
(br 54
(br 198 (k 6 11 0x99a4451686b592292a54c50cb7f9456b8af48a6223cab3fd451b3350e67fa8a551c4388caa95287914ad92a58b6d) (br 214 (k 6 14 0x3fc9131494d14b5068ed42d664bde2d4a14b533289da6a98a95562629acbd0714b2534dfe0cb3450b994668a36ccf948a1164a52a4d9628a99567fb6529264a55156b6d) (br 182 (br 98 (k 4 6 0x1e43fd4a50b644894258ca4a9) (k 7 15 0x5082d1a5966c9a2ff132859b667abc6da446d91e7fa8ad70896bcc493a76988459b668964d9142692658b478db3455654471465357f8d0a65a94668a23c71312d119552a526aac8d7294c3a98af559274d468b4dfe28469a65a9a28d121652b5)) (k 6 11 0x5141a2e0d664a6919e68a44b485d266b2949554659150d7f5ad07a2a541145a4a539a2ad45092919522c5))))
(br 98 (k 6 12 0x133957f9545a943591594a8ea50b5c3c9524a957508b336cb72aca72a4652847220e951665098e79ac8db23f3b20f650a649cfe3a9346da8532b9) (br 90 (k 6 10 0x344a125453bfc9130c94a6e29dfed71395864e264956980eadb590e499a185393e4b90a48e84954a66ab9) (br 58 (k 5 10 0x1fe992a5a9464514a491166b5a0e9483946532b90c75c8997f9ae2e49a49cff35eaa85) (br 74 (k 6 15 0xd712795863adc9333df68394e41dae7fd5c9ba3295a0f895fc7f94e83dac48929465355c8caa6535a2d84ac8d7a28ca2335920f3509a67a6a392657343) (k 5 8 0xb32843ed8e6d99eb91b69da446594eff1764ba4ed7)))))))))))))
  · exact (br 156
(br 150 (br 130 (k 5 11 0x1074ac605bd654b929ec79a8c36d97d58657132764fe8683a57251af0b) (br 98 (k 5 9 0x11a4c96288a6e2bb4f346531326a54ae489962d7) (br 146 (k 3 6 0xad36dfe619aebd) (k 7 15 0xae9f49953d3b4c442a6ad70913a932b322661b445e96218f130911f6268ca0f4f4eca78db44ebaff2e66a11347d866917a3fe6a889f565152b93a8ff2e50aad02e58eab9d66a42a225886b9a57a9d02f7122c9721ccd53b898398f91fb293244cd729d6222658a44c31a2b9948b331c9f2573534622b5)))) (br 106 (k 6 12 0x2de2863e4fc4c13e5f1fc50a3e262276f57e2e8709f89a3f3b22e44d3ea708d4f8d22fa3eb322624a9190e88a0a8926a5359bfc6da562baa691ab39a8535671f1fe2eb9) (br 130 (k 6 10 0xaba8e2b487478fe29cb314e59a1c43a3ede314ad29e9f130de2569ac4d0747898ac7174eebe36cc7a7ae48387e378fe44d25b7a2eaf94ec31b66398565d0744d662273554d5aff) (br 158 (k 3 6 0x1af174652349511) (k 8 15 0xb11ae68ca4129626275d2c4afc456a117445232c56a7dbe839224b908f439ae48972c5468b90a35c9d444c44b111a88b153b352b2589526b9a21a295c4c236268f9634f29e58cecd79ad342449f8982e51a4993e618c357cff88cd56aad0c7b78be2d4874788f344ada7a3e23cfa46489a2e9186ddbe3ea123ed1619134655f53d1f54c8f6b859b6cb1142599a256c4c344ad2ce2707296aaca423d4b89c2caca3f237faf41fea336d7a15aff17ad7588bdca9072b26d962ff29658946d70d2b99a8d729e5cb1e7fc1e5325)))))
(br 159
(br 150 (br 127 (k 6 15 0x24abd2a492b6d5a13292b6c772a58b071466d9112d52558d23b3a0a12a4b95a5bc2cb10b585a8d0536d63838b7d75252d48ea0eb0cce86b32228ca46d710b48d622d5462230748e96cb) (br 107 (k 4 8 0x2870528f4b297074cd3716251a228ec8d3b) (k 7 15 0x11f5245694e658a315a5992968b6cadc1464a92b7d2e0e998db4154b9596353ca5a0a4b2966da0a5f1a46d9cccb253078fa471d4ec5994e65919494829b6a5c746da4b3124b4f8389da3a88c2e5632a99ac3050a1b6d6752e52a9a9a56e6b4f083d3e0a51a9763083e3cdb4d6e236d4794ad25bc75318f91d4ee46b9))) (br 127 (k 7 14 0x5aca32ec5ee4aa4c44414db554bed78ab3bc742b63a5196e3bcdc0b98296f254a56155d660db92a22b32dd578ed6c1b658a0b254a56626ead2e6771524bb463b4353c2b35b22cbb28e3ad7147345114d64a3072594a1707) (k 8 15 0xd52ac9d0db2f8ee53d0cb58a355af65d9b7370c79eae651b2c21e6ea7c2c354c7ab96e65cac6a92a658972a53b519b71f29e5dd4f9b9ab230952f60a6aabaaaa4a4dccb0db348d53c9328cc7d2b26ea7c2c6ac8e3a9da44a7a76519b61467741ccb31c5e2576729d4f32c2ed3b59a56549b71f23ea799653c8ca8a77171668b952b1a9f07378b329d3727acb2862ecc725d2a166159bdb636ec0c14d55b9971f222a69972b12a415528bc1c36d76357030b2f84ac7d0b48c25d2a368ef2b45c2f90ec72ecdb3fae4b386558891a75298e91f465374951d4a57a47c659856f2156ad7)))
(br 162
(br 153
(br 90
(k 7 11 0x47c9f2a69ad7d4f1a2a9bfcb0ad683a4b9f2167fb1c44d0e9892231c95345175c9176b9fe2cc9f13f2b13f171115ca52d122e689fc5c9fec7eda14839a28fa9e3793e7f89497335172c745c5cb450b6f29eb0a0e7f94f27cff15f9e5ad6141f3e5a5793252928683a4a8e9ff8f1ae8b15d0b5d)
(br 106
(k 6 13 0x21429e8589a1d3b4c45094e9114259bfcafa9eb922653d0734a6241d227f9736f18e4f9fe0fb134ed31107948d24ca44b93fd0b5d12b45e3a4f90e41dfe45d2b53d729729e4f9febb)
(br 130
(br 127 (k 5 9 0x4d50711e89894c466a63ab55309f468da2155a2b48d548ad8888d576525c63ad1) (br 97 (k 5 6 0x1754f0c78f8dea912a6894e97083ab4a78fabebb) (br 92 (br 167 (k 4 7 0x12b4c51d31f4329b7542d07) (k 6 15 0x42c639b7132ea8394d50eba3028d2551d2b49d29d5218f8bb78254c7c597d6744e9659d769dc7c8994d8fa175f222a68a9239968f)) (k 5 10 0x4294f4384391685b7887ae88d21d2e54c4d3b15ba1a9b1d))))
(br 98
(br 93 (k 4 7 0x4463ea7ae447db695a2f1d152d720eff) (br 84 (k 5 7 0x11114f23d0f1320e2c4fa68932ff162d723a888eab9) (br 75 (k 5 8 0x53494a92255728d1ae8e88bca69a751a22ca92992262e91941cd1439b711122439aeb1) (br 174 (k 5 11 0x53d1f3fc7fb1c838286268fa2f4d50c2c5fe439732541f1e35d1685) (br 183 (k 5 8 0x47c9f3fc27c959a8b323c8b6d9312e62e68a144a9592e66a68a9219) (br 66 (k 7 15 0x44c53e268711e9112b310b29aaea4aae4d70994a5b6a9a6aff34e47996b5a4a838b10cf35254d1ba8db4acd1d48d14d6b6344e223f4d5ad6732d2514292dd471e78953440e45cdb344fe3fd314755b1c58fdb) (k 4 7 0x9f53c19db6ff0db8fa9e4f9fe1f1fec7)))))))
(br 146 (k 5 9 0x61c7db668c742b5b619294ab6ba34553b7976ff41d2b) (br 142 (br 74 (k 4 7 0xc30eab9244ad8c9a6aeab5ac22a4ea9d) (k 7 15 0x1174ad352b64d6c2ce935586ea889713469a9726a5862f6f18e4456150d354e9610eb4d4452f5d1261053d36d3a36c2a45d2b12a6a5351136c61972ad22aa423e59ab5b69aaec54a32aca569e9134f62e6da6a24c9f3255a8512b5c5355655a5c9ae689354ad7756e86585964d73a36ca90c96da56ad3469a2ecffb58d14d6228d)) (k 5 8 0x1132e4ff2267f9729714989a2283a3f4b1726183924dfea9222bb)))))))
(k 8 15 0x29f495c52b36c6bb0cd1256193352a4fa3fd3b4c4a7c4c91458912e54e0a754c4cb0af254c7d074ac8fa234b23e889febb6188d4751168ab4888ff64c94a49494c86da96a1c7c4cc4d07a791325683dad4e26b134a50713319bc846933134ac89c7da2535114acd192b141726bc7d0744e9e23eb923ea954c8f9fec711d5cad32b35d862e4052a95ccad5353894af2952a53208d5c9226bc7cb8c753b0fec794e52d1fb8a6b130955cad248a268ecada30526aa49134754f49656235a24ad5319294cd461a3b493470214f948b264cd55323a85d248fa92d1b79795acd149696b5))
(br 165
(br 150
(br 146 (k 3 7 0x9dc1531545115e4c9) (br 143 (br 131 (k 4 6 0x474d71b6b92baa796a99a92ff) (br 161 (k 5 7 0xc72baa8b447f9a22b4d161a9edb252afd2461ac72b) (k 7 15 0x48a674d1a295a92a992bdf87fd36ce2ce95d3553ceeec59523a7a662e4c94a69ba70ca56aca54d4d8296aa322660d49ae965a7965bc889b4494952519935d5e69b931618e9635e561b29791b74d82aaa2666bd84a753d8b890d15e69b7f0a9d7652bc8152ad61afec715a5ea0aa329cd15e58d2f333a6a93750d79194d54d497f92b3468e35d92cb))) (br 133 (k 6 13 0x10f375b56156c48cc5a4862afe67c1e6a27c7f68c4c89a0f6313534626b9292a9a23314ec4ccb5569724ccb5314b983bfc5d46521553595353457a62929828b341d6ad7) (k 8 15 0x13518aa4a6a186db1ad733735ccb11d63ad618e2b8bd3fd756f7f992474afbfe920b5be975a264cbbb9aa79294dd4f68d0c604b9569a34d9ac4c0ad8298a5ab444a5a33589c445c98e63e6ea78afc44c9abac32b05a95a4ea6f492e66a649357f89a97254a935d2badb53c41572a4b463a344db4c4ff88c1c23d77c7afe2e59eb7935a79fe0bd95a6aa4d3ca7b3c584b9abdfcc5ddd6f26aff51e3a23a9d1cc914c4d72e45957a21d792f66aff839133451d30e2323))))
(br 168
(k 6 10 0x9bb5ca190792a574f0b9586261aecb8bd7c88abe29ac75858b8e8c754e0a6ac7c2faee4388ec7d235dd8630d8950e9f8f0db8e9079a91d47d314460aff)
(br 180
(k 7 13 0x2cf5750e263fe230555447cbd42e0aaecc4af957a789bbfd7342c88c7cb36d86b8df6f155584cba6c7d5f8b95f32d1753d1f95c754922e4750748ede226b930f1ea7cf4137aca9a9dabf5d1af5359e3e35e1683a5725)
(br 186
(br 127 (k 5 10 0x9d44d0b4a42f5556893747db650d119ac744a66aa9ad4c523a98a528fa2283c1483972d5) (br 143 (k 5 11 0x91b0d1335e9ab09ab1d1871152457ebab3aa725) (k 7 15 0x2cf131355553d899ae98c1c415554f6268e9af1748c32c8f89a6248d863f1ae619bc2f44a97a8f2529eac25f8995930cd78bd7c6cebe1558ba6aa492eb3922314ad474d36f898b7c5d236ba7c256c2a7a8f26aa4ace47abec2b427f1599aa7a8e92254a7e264761691e3c36eba9ab1e85a0a83935585554f54989a574f)))
(br 198
(br 192 (k 7 14 0x20ea6c4d2b48c4fc5c619fe4ad4f9aa6244d0b94c145355748e6b5516b227434466a98aaab52265ca568892b98a92c5083cd6268ba468fa0a88b54c2ae6b0a6a415356891763d1f95c7489a46a493ec7a9f3d2626ba5295a3b25) (br 127 (k 3 5 0x105355a915a6aa2d3b) (k 6 15 0x4751335d5b216a4aaa98a7a82a5689a4aa1a0f4f14f89a468be3c4a6265651d8bd7c92aaa98a931f)))
(br 204
(k 7 14 0x29ebecd5855e4b7b1ea79ff4958448e6ab0db53123a98d5442d7998a5244e6aaac149193ec7a9f3d25725123123134ed3135d3e6256d42d134ac92d854341e9e5dd31af94341d114c5498f835eaeb5a871d444d5415ff5d)
(br 216
(k 7 15 0x29abc993351931d20b2949489a2e3263a92d54a9a573112b8ea4b61105357125ccf4142bd2b4c59aa7b491858ea0a928aba86a69aa5cc753d447129883ccd6f24953535492d54899fe92b0b05948ad3fcd564a935d)
(br 222
(br 174 (k 6 13 0x11348c48e3a9d848e3c97899ae9f41c85a0a89a56b0a8683d3c117592e4c98ea6a415355365291a0e88bfc29b593263a8894d98c7d49) (br 143 (k 3 5 0x64b0b1d49549) (k 7 15 0x2cf1348c4d6268ea2292a4626b13445254c4d78393741cd78b8b3b44b331cdb45d49178a4c4d25474c31f8d730cdf6f276525674d49125c5f89917495ae9f14352626b0a4a83a4695d3c44d11475299a9b6a9a92ff)))
(br 228 (k 7 15 0x494952f294c14c51fe8eb544fa9e7f9291ff3554cdb526de414d533aec62aa42b4c563e6a9892982aaa929354ae3a35e7a8511d7f9ae414a1488489fe94c14c5354da3d17a629aa354ff5d8c5549114d5254f50a552daaaac282a4a88a5298a922e54927d8f53e7ab504de2691e3cd74fa0e31255c2d2b44d6150d07a7913af9435350541c89a3b114c5498f9292aeb5a86a6c751125305355ff5d) (br 192 (br 158 (k 4 6 0x10744cc49929f63d4f31ea7957c29ab49) (br 164 (k 4 11 0x44d533fcd583a5295a2f354c55d) (br 146 (k 4 6 0x8e9af0b179aeacf1f41d2b) (br 142 (k 6 12 0x1612aa5aa2c56a56a15f48ba569a924aea2e95a6482a6a6a9e482b6a9aac2aaaa4585554ef0a9a9aac910554a62b0993a92c219785a6a8729) (k 6 15 0x2bf4d53cc7aeea68af431fea7c1e269595f27e2e91cd45ae268ba530547c9aadaac8619ff05a6c445360aaeaab31))))) (br 189 (k 6 13 0x53d3b44cd73fcaf9fe3d0ae57cff1e802192d683aec47ad665a0e6126e839074ae9e8babe26eff4f91d4463ea499cafa3ea48d730cff5d9fcb3abea791149507cfa5ca79fec7) (k 8 15 0x26b1348c356264762f5f1bc2b313c7a7c89ac2a1a0f4f0a1d65618ea62919059490535622ff0aadc56d8ea622e57935e4b1f52441e4a889794a5595ae6a2e6c4aeeb6afb59585298e89aa7692afb596a52982a92912264dd678f8b5c4f1e50d0717d3b7f90763e9fdb12ba793e36dfe57e3e22683d3c6bbfd1f458ffc788f57c83a869bbfc98a9292c7f6e3fc54d057fa3e3fd1d72d7748f1e610c2c4cffc7a14ffcf16b8e95bb0af229b1d414d523b619491d888b5c75559888e9af0b47d2b41e4a9ea939f))))))))))))
(br 168
(br 153 (br 93 (k 6 12 0x36d17262828bb96edb4163a9d8a196e55c74bd415866bc7c36e3f4f0ab8ea7c5666aa9a92225574dd4f6da0aff) (br 84 (k 5 7 0x64a553513d6b996bd1865eab488913254998eb1444531474d17f98705) (br 174 (k 8 15 0xff18a6aae45eb0cd717a2f52a8298a29daa9116e8b0ca46a0a2e58a2e5aa5690c35cb96292a6a95a791726a95a5199c89882c7d4f57d862ac354c531cd22facc8e8d2a4b44c37f91d26ea1af4c56b9895f5715355918a692648b9b6d55c9848f9feaf91f53d5f27cff0d55ca9264ad44f9fe37cf91f30d5f53c9f17aff1ae5c986b53388ea7a9aae4ff6384ee471f21689a8683d3d5f29e91bfc7f9ae9f4b8ac57e2612a50db689a771f57c8fac2a1a0e6ad3d7218eb33145cb45fe12abd474c56ba141ab778facea3b1e5aebe12d5c98b4de266bc7cb0a0f4f22ea7d7c5ea6aa498a5c9a228c8f6dbff3e2574f57c5ca0b1f18aff338b09566a9734f45c5caa6829ab1f17a689b6ff57d2e3d) (br 66 (k 5 8 0x21ca9bfcd722621e3a56499344c97f959534ad27ad55c88baf4c5475af81) (k 8 15 0x15f13eafc7434959624899aaa668888a3aa9d64892fa92ff11f53d5f5694253b0c444bd208d298a3ad70c59aab26aae42e69e475fe2b63e27abd47525414c52b6ea1734f23aff15b1f0691d4f4d51aabd2b71a3fc82b0c8eb5cb94e8bd494ad315059688d0bac5286b0af4d52b42e4d78fabe225237f8f421dfe6191d6b9729d0c5899b69ea0b2ddb86ac7c91bfc5cd3c5e92a6297256cb456f548ea4a8298a56dd79297))))) (k 7 14 0xbd3248fcd5110d243a766898623288b06c32e55a8e8c317288d9d6aa30c99a9854d54f30c9ab457a054b0ca75ca9264cd55a264ff4d51162848cb7a49a31d3245ca9264cd5115ac4caa90a599a2344994458a928d15e88f98eb2b0a8891f9aa4ac32229156b6c9897288cf4a9a6254d3244d0720f1f4450b548db224d123e9dd4ed23446db2ab6a641a56d89a16a94c6f305))
(br 171
(br 150
(br 137 (k 7 12 0xdb4acd12bab594959e666188b265335987525685659a2bd091344a72e47d428b94aab42a5b65c9322e51a3449923652588a74ccd15554388b146d93d638b3ca4c768865d0ee231d6195c145c95d4ac94a46a7d24e634549b78aeb1cd14ad0ab5) (k 7 15 0x173194cd4f51c6dd0ccb0b3056b0cd153e3adb23a6b8be3f99f5ba1a4a49667074ec98a4b2b05696ac30fed7286a4bfd318389add4262a4d3d2b47a0e59b6e3b2326a2c635d9c5e96ab14f5056b8489729519683a6eb12ba5a9524ba8c9ba8edb7f89ba4695a6aa3dd445a5668a66db4163b0b))
(br 174
(br 127 (k 5 13 0x1666bc95494d411edb9bab6a795ba19af1d48c6bc449a90b2a547070d12d54f8ec4ca1a0f05) (br 79 (k 5 10 0x4398e56ccb31d37919aa8bc7427488a3e3a9e91136daa2152222248c74d31311d85a26d7) (br 175 (k 3 5 0x82a3a6ac4c89a8717) (br 167 (k 6 15 0xddb06db32d3b4794e6bc744f5af0b4ad0713d6dc4c4c4c395889a3db63f105c598a2aaa6c15494653d89a0e989725f) (k 5 9 0x27aa6a3a65c4d0b48c61a624f51d8991d8593b91a2e11ec8c4c7e45cc341d0b35cdf6f)))))
(br 186
(k 7 15 0x4752330ccf922989ae9f12595a2ea9a6b5f24695a274f26aa4aa6ff117af8d74f94d48e9e4d54954dfe0718644c914c4d74f92b45d534d6be48e9e4d54954dfe1923a9198644e9eaf9537f8f435d3eaf913a794954dfe970d14d52b45e3a628c33fe0a4767aa913536d537f8feafa2e474ff4faec3fd239a9054d5b64c5134f6cea4967a991d30e2f6f)
(br 198 (k 7 12 0x15f3fc82a9a9ea4a8e94948dbc8eacea9a2e95a14af8bea793e7faec4754d82aaa415559eaa49da3a619ae899371f8a4a7b132272b3230748d1e42d234ad13a788bb1e91c753b53c526dea79524752e48c4cd74f88bb071d5b505495554d6be36ca1cd54954dff81) (br 204 (k 6 8 0x415254f51d24aaa8d59ea3a972bea78be4f9febb15582a7aa90db4ae4a5666a30d133fe0a4ad358e889dbc9f53e7b81) (br 192 (br 90 (k 5 10 0x5553d4744f5726ba264d63a7f98445d13b78d71787e2fa9eaf9fe3d) (br 66 (k 5 9 0x9ec4c8ba569ac744eede898bea7abeb935c36d059aaa6ff) (br 54 (k 5 10 0x15f27cff1358e86bcd57a474b96a98a30cff829846b9721f8bea7abe7f9763d2aa8298aa9) (br 78 (k 7 15 0x1135e98a829ab9f20a6aee4899ff852471d186a787e379aeaf8d74f94954dfe61117cfb7245f0a8e98e41d1744c9f3fcc36f2264f868c1d134ae9e5855549535af882cd54954dfe3251722ec713e7f8ff63986de1922644e9e35d130fc89d3edeaf94954dfe3d13ebb23a628c33fe0aa9) (k 7 13 0xcec2a6f4f2ec6ba261f913a79776f26aa9a92ff04ac4c9fc792b4d69e49535af935525537f85ed3c7f57c6b95a9f26aa9a92ff0c8c54951d09f6a98a3557a30cff63986de44c6a98f4f292a9bfd5f18e53cc27fdbc7a4ad172ccdb27d763155255))))) (k 6 12 0x16729ab3b6ca6a3b1729b535246aa7a8e88edbc9f63d4f35cff428ff1aa8edbd3a972926dabe2fa9e4f9febb22e958ff82a7aa9)))))))
(br 174
(br 153
(br 127 (k 8 15 0x129444565752c5118fa1683c94254b3ba91fc2aaa35cac9b658946a6c7c51c1e4abd18e5e9a2b508fa0f5992a5258b142a489df57a36d134693aaa8ad35d9f969592c58a2262c8f4b15656b3526a51d756256b584add0d2a1ae675ad43c194f23d0e5ad112b743898ad2d5352e4d751856d0d312ccd1554a6ad6a1b1418a9e68af5b71d088a465324689a229aa250759888a9e89b6d72d51b6a9a6a54888c7c3bd0c6b688d14492d475255acadd0d2a23ea7b451e24ad18388f44cadd0d6b41d8a5558b56c2b71fa6a77732de4bd0c5dc1d6705) (br 107 (k 6 14 0x286d145c67c6f53d1f23f6f25c7f4e92541e521fc6f47cae48d1347af48f9464f91e23cb94280e338bd27c853f96f47c7ab508d9aa4a8e962c5) (br 97 (k 7 14 0x45c918deb0dd52b1d2be8f9238ecd44aa2e83e1468d553d15a5da5683c949292a47d4226a8ea7aa14791347d2368af431e3e83a2e45d1a14654956a998f1f41da25e88ba754f051722568f57c92c7d42b5) (br 92 (k 7 13 0x45c7f29d5b50d3741c639b7130db31e260c56dc4e6e2ae0e95a3c5f0db8e8db31e26356561568f32cbb838bf4f28625c6592e7f53e2692d7c4ed259a96a2d5374c6b255543564a1dd4628adbad35258e9322f24e96f8ed352d464968c78ec950782905475258893545d2b256a7b6dab1f) (k 8 15 0x29f254b447d3751d5fb183ed36ee23264dd43563f5911e2acd58fb6d054acb0c2e9e354a360ca7b6d05348ac9526da0b1f29f0b2fc7453cafa863fb1eb78df1729f238ea1c45c2a4c93563ea3a2edb4163b3b29e5392e0a6a199651dbc599966714665906c714253aa4974f8b7cd4c714259b6d11478b5d9d074dc65d7c973f94d42d3b13a9b92f5f2b28c8b331c976da225ba3ca69aaa4a6296a231f08946459216de4d5b3445174ee3e4dcd5af8c54b9fcfa444a6a8683a238f6a41944bd5a237515c31d118f856c4455a8d1e3d11e26569524798f8ac8ea0a62a5d2313)))))
(br 183
(br 99 (k 6 11 0xad3458698c7d470a1b6e3e82c7436e3eff15b36e9e535315553d91a22b59235ae871312989a4aadcdc7f937446270b) (k 8 15 0x6a4ad226b69cc5e6267d27a82b5c88a0ac320a928db56ae45f7125875294a0b1d2ab4912a33ed72b57aa490b47da2314b96d9fc8897565565554bca53351ae659d57a928d16291926529525138e91182a44314ad4148b2caaaa0ac36d8d732cad5e9132e5a2a4882af45cb6d1352494b452215abd344ff690ca4a98668848973350fa618ab5c9d42e58648a555a2f4d192889a75b51a25edd41f49156d9555193358e94354d4744d3b42e0aa30b94a4c927e6aa492342d07494988fa4a522cb5e8b916489525a2b5))
(br 201 (br 90 (k 5 8 0x2526493f351932b131bcad264a52bd2f2b48b244b4494a3b49) (br 81 (k 6 13 0x34430c549127d2466a5c86d952c32e4eaad1723fcc34ed7b251223e9ae5ca544a8fe30d7a2e4bd30a742865edd495568b93266b1d23e7fa2685a7705) (br 72 (k 7 13 0x5caa69bc7c1dc875ea6a6dbfca49129f33c6d8c5414e636c9db450a7f1626da264a60a5699c264cf5ea4a8e9256292982a5c82ace95a26a49b668da45ea4a8e95a4a60a3150536c629ccfe1b660e271f57c8f1b6ff24a9f1b64f9fd3b9f) (br 63 (k 6 14 0x14d50d1d9ab0aaa98b130955e98b7521c1a5315e98a95ac4bca525cc1401d255cb6c5e93b689b769) (k 8 15 0x1737517a5698b132162dc8f5eb6c61ac454d4fc4af24ee53051628290521804589b6898c26720a4151359c4659cdb2b953c787fb6d131fe5c987051ccce276db18b1359c9da0ea3c1433c462b8ce459cf6f692469d8aaa6abd2fead316262f52a5acb75894d54d3b82862b6c9513ab118b1328e9dc16d207d5e95a62c4c899fea7d9c9297adb253050c56d92a8993b82da4c244d05184cf9f1298e972b393512abd12aad1aec58994f27cb76d8c55889da9f895e49dca60a36c62ac462c4c619fecaada5ca3b05b48c32264315a4ada46ba265c87ab49b4ce3fc9f2266da0a61226829623990c3162651d3b829624942b9cc8769cf8dc97))))) (br 207 (k 7 14 0x9bc4d2b3fd0b4ec2c63e4ad4f8991321cdb2c531628db8e84ac7d3b42d132469dc75465860b4d2476b28e98a7a9ba570728f1102c4dba3a92ff859372e4c3a989bc2d53173258f91d3fe46a7a56197a6a0eaaa7b3756d2347ca6aea9b996bf94d60ec34f89867996afc4cff5ad2548e777b) (br 189 (k 7 14 0x17536d052fec79374f6be8fc4c4d4b736e274f2473b14358e3e9baa6958db9188928c47e0ab789a76b929e8f91f5c95f4eea627b0b57d4f4951f9bb5c14f4f4ed3789853c4e5659ccf91b0c50d258fa0e51d83859435ad535de469d9234eece48d11494b531562464ad17acb2e4a93149a92eb32aa62d24c78981f4998face88a4a9bd0ca6aa70b44d3b6d9134ee0aff) (k 7 15 0x10b24cbb20a89c7c8fd7ccf1b636ce636d767f2229d9498e89a67a5c36d7a828fe6705cab4ea4a4991a91a1729dab567234db9aaaa2e52a2563a0ca4a97a4f4e869474912e60aa31fe6792b5248facc8e8fa4a9866baf4a4b449e2f4d12ccce0a36592abd292d13fad463cb1a191f5dd375ae268894731f1f33d6b4464647d237f95f3fd3554d3d51e16c7))))))
(br 150
(br 90 (k 8 15 0xb93ff3e33accbd1356ba7cd113e344b32277b338ff474c32223fd8d8e2ccd11666899c899867fb1c89a0a9edef6e22685b1c959a2671a27f24a388d154c61b1d177bd591f42d2341d114973e3452b1254ab065893b828b5a47494ed5589e7c6490b8292b8996267113689ff26732563fd664f97a68947414c30b99aa92525a295e4ce6414ff30cb9082906263ea767f9134163a5c986731494ed4356e26829629eedef64f0c91729527e6a4a5535e91d2e6563fc95c4d1d638b968a14898c34457129ea3e257911148ca441d6663ae66a42d11a992922246ae51d6881cc619aa531314f89c76936f) (br 130 (br 169 (k 5 11 0x143c5ae69e6ba631f23f294942e49992ad699bfd11) (k 7 15 0x57d6ba1a76a6c4d2542d1f1673fca6ac34f8994351e0e859434c5475363e2c3435353d51f1e51d3bc2b6c47cc34948fb46869ea8f711134ce9ec705cd36f2b8943c48b9b09334ed43585fe1ae53a76999ff4316789a869d9fe99d3d479485869eafc4d5b4cd4783a161ff4351e233522661855da4994891353c47d13a6a769ea0ea3abea7e2c99a6aada76a7e9d7223f4d4f5432274fb09334d53d51d8f2b)) (br 98 (k 7 11 0x83cc44ca5246a551d2464cd4f223257f91198a762d24898f4f276a6ad6a1a23333463adb13326a91a9d4f3a8a734652196a1d25292e51a36d322667fd3495a875f56d5588c4c27733495fe29c5492f332534f8984fcd5aeb1) (br 94 (k 7 15 0x264a4a561f66b134c51d1620619accc9989a7ad70fa4caa6951fe254a34c875114950dc672de33a147fa7650dae48a3a98a5c50d2e42edcbb99acc9a90a1627d7f81869e9990a7d8991d0fb133484a93b42ccc7d22d22ad2ce8993254a7aa9824d2469225192ec51aa55ac32468f93d6ba76525194a43ea54858988caeb358eb4442d3354cc732dfe6898654daf25) (br 146 (k 4 8 0x31cc31b495245192e4d1) (k 8 15 0xba97259a548c992c4cd5493458313326ac35c9a2db03a9866a13cc94aa8c949623fc912e427cd246a2230d931311d2e4c23fcb94b9766b030c4d1a889943491a6488d32a8cb19a8612269d9355263a7d051a6735615656d98ec30da9998e95ae45c863a57751763a18e7d2e6269eaa444d653ea3a1f4d253a5cea13f3322ca726624c8d5c9223e916db226d10fa48a62b14f50a18e7fc7d3b0a92c58713149464c923e63aa4bb61c7431d87310bb468518a6a90c39aa5261153333aae458a452aad))))))
(br 186
(br 93 (k 5 11 0x2569aa468b90f1d0db8f94f378feb920ac335c8ea7cd38a65b9666ba0eff) (br 84 (k 6 12 0x1135bc8736c7f9176ba5298aaa0ea9aa863a2c53128d1d65af450ede951fe98875114852563aad07fa4c9f30d5a15b354651d4a5695553a5ec1417313162d79aaaac5) (br 75 (k 7 14 0x95a4692a2e98af462d355513ab695a6897b053546aa2f3d0ad35d3e45d1f4159691c74b3a92599a227d673d9173454f27d562f54945e1644cd72e596167131868f6d8db42ccb63834bfc8730c4f57a62b5d176f1494c57aa6aaa2b4bd829aa9e8cb48e3a0c99aa629eaf45ea2f1d15a8e97b053145cb56dfc9) (br 66 (k 7 14 0x9aa0a8caaa9ec4c584a6ae66aaaa7a92d3c8bcc48b9175c535afa3f1d26ea9972d71299a9a2a9bfc23a3b9734f196b5d0c7fa1694a2291d353d9a8354ad31542d4917133fdb64c51335ece3fea65353d474d754e2f6f20aa695a3fcd75e95551cff4d63a9e86b88b89cd422ca1899fedb2aa9ed9c7fd4c8eaa66bc5edfc9) (br 228 (k 6 11 0x1aa5ecd5554152528e9ac74a7cf49e94f50cc2d353d9a8d5315054f5b630cff35ea64d5315553db394d4f4c354cd78ba936f) (k 7 15 0x15f47cfa619297f8d55c9af3526a9485ccd69a9897b055547f9ae98c94a6a62b0aaaa3a6b1d29f3d27a2ccc727c9ea8e8b66c43a3a61972ab5aca6c2e6a2f49ab54c526b054f5b61866ba86adcd5315553db394f27ad730cffa98439974d4f4c335d538b853d424a6fb352b2b531531556936f))))))
(br 198
(br 192 (br 142 (k 4 7 0x2872b1053569b174d53b22f3d) (br 146 (k 4 10 0x10730c5356d585556d9299abfcd729aaacc52b) (k 7 15 0x564b1a6ad683a3250d4d2275f3fd7a888b9a32bec4cb96a9115acd42f47fa3e91d3489a2e91a0ed52d5439ad553123298ab6aaad647d5f4ad0b45ca7cc453e6affa68bdd356d565194a53588c1441c829ab1748ede105a6aab1346543a793f3d))) (k 6 15 0x4154d4f525475490b9344954693a535492555a233056297a4967a6aa3a9731e7f89eacedb1ab5345ede85256a9905474d58b9fea4aec4f56b4454d82a3aa9))
(br 204
(br 192 (br 158 (k 4 9 0x48d1db095b88a4aa1dbc9f2874f) (br 142 (k 4 6 0x1354c5715b53b22ea1a4b55) (br 130 (k 3 3 0x54d4720f55) (k 5 15 0xb5b3abd2d4c52b5ad35651a236d5f6265ad116d883a5291af6b3354c4689b69aa5725)))) (k 6 12 0x1551724150b2522f3d475490956458328cdb9289d829253567a8ea5c82a7a8eaec899729da8e8caaa8ea7aa9))
(br 216
(br 192 (br 66 (k 6 12 0xc964519898ff6bcd531113314ff9aa63551b7251554a6264d5297f92955573051176da569ab22c1a0b1d262a78d55c9af3d) (br 54 (k 7 12 0x3dad6a1b6d8324b674f50527a8e9534d5497f8bd324fa6193d49495315ae5c98450d6b6db06b3a0a9e931555355245ccf4c22b1435adb658a0a20b4d5554930a7a3d1fe8e92aaaa0a26aff1f4d72e58aa9) (br 78 (br 84 (k 4 6 0x26ad732d1d31483a2305) (k 7 15 0x9f4ed4f1bca4bfc7d20ac335c949a2b907fa87351a5255e98a2e60a6a89ac4d054f63a9710ea7a76619497f925315ae5c887292ff30c9298ad72e52e191497f9ae4a4d15c8ff28692b5cb94b8ac57cff354ad3166a23335aa935554db8ea4a4a60a9e8c945c4169ab0aaaa4a7a61b78f435e3e4f9febb)) (k 7 14 0x17b1d1295ecd52529a3aa228397b0517653972d53148e9354f4ad315054969e54d35525fe8f8b114e5cb54952b4c520eb5c1525b788d2b4bd1fe3728c7fb1c6a97a9715a9298a6a8926385c9fec730dbc5647482a4b4f22658b0682bfc56c7c9aadaaa98a56a0a5563a929195267b6f1e892b22db60c92d9d3d41577bd)))) (k 7 11 0x4753d27a92a3b6f24a9ea3a4f5052f4d54b8ac82a7a5ca3a4153d3548ba231d4ba7452662d49728e9b47fb1e534b3c948bc7458cf6de8503dc7d6b2dd436da56474d58ba92bb22e95955534a6c760a28683c167aa9))
(br 222
(br 93 (k 5 7 0x1370fd071865c9af1f1436dd3c9f1059a94f6da92ff) (br 75 (k 7 15 0xb956c14d54f51d24a26a7a6aa3a9d1255e8929aa82af4c51f53d172ad199253545698a6a8f4ce0ff3566ab6a0a92af4ad4f70a4d52b45e3a17a46cd5054945e99c3557b852b53d2531d4285ea4bb94153d3547fc746aac29e93d92e153b81) (k 7 14 0x5554d4f4b0a231d1aeb3c954923a619ae31d6a216d730cde30c6f1f8a4acf1348d2b41d1e35d1722c6956d2363d3e4d5554153d26a68ae53b4c4c335e9e1f5252e4d78f892b0adb2525ccd553525ff8113d6dace536a663e2e13e478be4153da788f17d4f3e9318fc4c23e268f8c7a7ae48fc745ea3ad71256d88ed65292e66aa9bff0285)))
(br 90
(k 6 10 0xcec95554f51d524674bd5f66a828a1cd525aa88b8df6f27d4f9e92b4d63b8127a8e96d4c4acc15551726bcf49ac770285)
(br 228
(k 8 14 0x105314b88b2a4b546aa0abd27a8e8bd314d54b8ac92a3a9e94d29ab8c949297a6bcf48bc76de8511f50db6958d58ba92bb11d82a7aa911d29c46ae5aa4a85898725568aac7505629354f4d5415075e8c52b4bd5d883b0abd255053155226aaac4d054946d9aaa988b15e6aff0d5468fa56ae4355733d17a92972d713d9a9438b91f95c750a3149aa0e82af49197ad50ad2f60a629aa36d2b4163a9ea147b8120a8e87d5548d2548e972d515ac513305c09254151d4f45e9aa3563a9e8ff82e050a32d4348c3f41d5f1ab1f53c9f1ae83bfd762f4951ff0515a82b15526d)
(br 192
(br 54
(k 7 15 0x26b1d26a92af47f972d5222c50694a4997f9870524aaa9254c57a535aa3563a9e913474ff82a14afa9e36d134163e4d5554753d4149ac96de4f54929e4fcd48eee4829ab1fc38a7a8683a47352877718a6aa0b1f0f8ff30cb96391d4ed4f44ca9a6aff35cb9428ac6a95a9ea0a629054753d428f48391d4163e2871f42ebea793e36d4954dfebb0ff9aa3a4aaaa444b1628c347483bfe0aa9)
(br 66
(k 7 14 0x19d5b464b234d9a8a6ac283cd531aa94d5560a53e7b134944ee3eaf9354891748d0f1d088a4b4d29b555b53d8298a5b5aab91054a4a6c45b617a8ed64a94a4b6ae66aa9bfc44e6a8ba329898a928ff4f44ec5e3ad7)
(br 30 (br 78 (br 75 (k 4 8 0x1fe92af4c520e65c153d3547fa3e919971d) (k 7 15 0x8948c92a0a6ac7c44d7c9bd3c474c5414912e5258f8deafa9e475257fb1c6b907a7abe41dfe47c871122fd7d4f1b94f3fd8e1f1866b9722e63e36d53525fe4153d54dbc2e4d761e3ea795336dfe2d66f0fc6dbfedebb)) (k 5 10 0xb19ab0a4aa0abd1f4325497f94e5cb54ad1618e95ac5)) (br 84 (k 5 9 0x6b9867fcd4aac744f53a9523a58b140b93fd6e65a769a1fe9d83ad705) (br 93 (k 4 6 0x2e4d527ca9bfc35e3e47d4f2f93e41dfe9d) (br 78 (br 21 (k 7 13 0x6bc7d5f166ff27c32e3e4f9ffb712332d1e1fa9e379fe4f8d54951d24dbca9a5691a9e6593e49492c7c4fa468ecd483a877724943124471ff2332c9fdb87c619053157244cb37fb1c5b8f6659133fccb638c335cb909883c15253548bc749297) (k 8 15 0x4951116c48e6aa49b6b71ff6b20acb1ff0712547ad65b9963fe0e490d78f8de4f8a1a0f3554d497fa9e3723e4f8877fe1c62a0a6aa4ab5a6e3463a30d1630c7d2e4b617ac33fcb935d476f10ea7986414c55c9855acb37fb1c2168cb5cff4957a6284aae4ff30e0a6a92b60d054f4db45e3a9723eaf953525fe4f86f27ca9a92ffdb8ff30c82932b96386f21cff27c5c8b37fb1c3790e4f96eb591e65a0f9f0f9234a51d2b4d53146dc15251865cb1ede5354326a88c74ad1b658c94c520f053552e19)) (k 5 11 0x3e963356153d1fe5388d5cb55252544a91a8e97b0523ac287d2c4c392ab45863a92a0ac5)))))))
(k 7 13 0x27cff1728ea747f9fdcf2be4fa3e7f87f8dc92a7a6a9178ea5d3a23c8ec7ca4bfc560ff1ba7453525af9497fa3e97094c3b729e7f91d4f79e3ff6e6d1ae7f91f23a89e3c6daa6ffdba14465555351d82a7aa91114660aa68a1c1507465239e8c72f47fb464a2f74d4456129ab0c5e3a4154d4951d22e8ea5d236f)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, true), (150, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 151 = 0 := hmem (151, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, true), (150, false), (144, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 151 = 1 := hmem (151, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, false), (106, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, false), (106, false), (130, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, false), (147, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 116 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 116 238 (0x8100080001400000000000000000000000, 0x4125c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x4008100080001000000000000000000000000, 0x4125c760000400000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080001000000000000000000000000, 0x4965c76c400000000000000000000000000) ∧
    ClosedState 116 238 (0x100081001000000000000000000000000, 0x904925c768000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 146
(br 127 (k 7 13 0x649a2a18c39589750d274ad428f28691a66243595b47d958a34859225f5b42d3325f2b6d98609e6d90e8927443985a2b313f4ad23256c35885da4f3542d468292b909b6cb1566192342d964acbb6a992a70db414c325e9e3b90b68a32d7) (br 107 (k 7 13 0x45d0b34c99885b6caca9ebbc5c1a4b19ccd521be8a59877d364972b2bbc173242c4ba4e246977dc5a7430d0525d7645a161152f2ddb636cd347d4cbab26d2ade42e964cd3f266af9674bc089730d059cca42de16919a50a49d1b5054c5b6d5) (br 147 (k 6 9 0xd550cac6998656c7ca1986858d330e566ab44a99622c49aa1c7d30d5626a876a8d3344959a2c34eacc9a98e4d53a0c723d0d2b42d335292b5bd86cb) (k 7 15 0x252d141ca7272539962788d2952e5d8478febdadb2334c69ccd43b7939139accad6f52cbba98894653911a8c8feb5a6695b2ca7a5659b6427976d35586d9773354c1a7599c9772b52e524ad1f63b0cb79391a4cf3649915d22579352dcd342d4332d8e4fcaf296c3948b3245ab31))))
(br 130
(br 156
(br 82 (k 5 15 0x54a3c8ba565911c2ce653a559fecb10b4eb6ccf1b60e29d61a26a99fed728465b1c6391ead) (br 152 (k 5 10 0x1865094e65aad3f22657922d50adb2cbb354db95a7e90bfc47996c7) (br 72 (k 5 8 0x4d6741c6aa268c3ceb5c9996a8bacc6399ead1326a98edd) (br 42 (k 5 11 0x14232cb32853a23cb394b0c4bd21cab32a9b026aa52d7166af29e2ce56ff) (br 22 (k 6 10 0x22c9ea86a8b0c9fa9d170c25a95b6756750dfe578af29daf590a732cd72bcd3950b529cad3762629dfe27aa16195f81) (k 8 15 0x56c899214bdfe949b7751ff474b4b3a26a1df4b3a864e9ab6925b512273d16e9094b50e6a89a4e95863aa694b0d3b49ca191e59bfcaf99857cacd749d21b596f54c8f31cd72be2e0b29d1b48d264c72b467c19c6b4a36aca452d40b59132579b2286a995663b0c5f66aa99ab1322ea985892e9d266fa6ab5caf34e545996a3895a508c349cd72bc95a4e96bfcc71535655789a56ad94734b355669e9eca4328d34c95256df493b54d381))))))
(br 148 (k 6 13 0x49cd70ff2bc1935eda53cd12a935284b4cf5553494f61eb235ca12b52b44d2253e635712d898972ecd30a16daa5862cd5e5bc972edaf07196999872f) (br 158 (k 5 12 0x36d170d21ae53d44d9528a5b4ab29d143a8b02acd4ca1a0e57aac57a266bb54c7) (br 150 (k 5 10 0x53976d92a453996569714851e2a4cb6f0d7a1aaf530cb35cd9a1aae97bfc529224aa74c7) (k 7 15 0x13f4bcb79fe63a5f6d1594ae8683acf7d20e97d94a5a7e97d548b9211665dcacdb7f8959fe8994acb36d56256995a459091bab32b4a25aa63cc4484cb50d561653a7f975156655f4acd4caca74ff25f51448a993a7faa289cc98e243072755350cff31ef24ac2ded129d3f55aa64e9fe5dd0c59ae65d99e6ea569fcbcc76c97914e6eaab3129463db5992ae97d455335)))))
(br 150
(br 99
(k 5 10 0x36d0b364898dea189a94b3949ca961a6697ab41f5232b49789891988b57f94acb)
(br 148
(k 7 15 0x1751af0729eadd34624c33284aa3aea229395a90a30d273fc6190acb4bc836d1a2a79275b468996aa5553922927428afc4d3b2ce90d5d395366a34533ba83fa1697185274e56a4a89aa7f074e42f2afcd467a7d370229f65186a3a549dad7527d0a7b2d333a88a32d6a4292a1b6c359895215a24d447a555a910ff4294f5254758d53534a7d5e6a49c4ce0ea79a36d246aa69)
(br 127
(k 7 11 0x4e462d3156c4c77156859bb434ac9996a61acc51976619562ac8b2edb2a712a30da94490b8c8ee53539a7a86d71ae4894aa389890c5751cbba789ac4d212c4a3538a54c92b4856a484db48d2b49d86cb)
(br 78 (k 6 11 0x2dea994e68ae25c589266fac332ad896a1288a42b5c2ec38b0dae22661aa50b1c5965c47168a9453d3d41c776b88544966692722cf122569a32cd19397691) (br 169 (k 5 9 0x8fb44b329c25d3949d8629e2629d4a36cd36ba3c6996353487618d129d5665) (br 183 (br 50 (k 6 10 0xc323e83b44890c36ca9c6194acb052b2cdd89a629390e1ec8b4cd234ecdb61861a1669cd52136dae8f) (br 43 (k 5 10 0x1062296ad132ca70dd29e266ba4e49e5e49e8e4d46bab6db9da168f) (br 36 (k 5 9 0x14d48cb6b0c692442466ab2a9a91d3d3b26b27186d7) (br 29 (k 4 9 0x32cfa5585a98c4c6911eaa88a5a92ac314ed7) (k 7 15 0x1b28f2326c9933534464c840c3134ed279a9674c54a5a8d730c69293310ea538fea51ae6186430cea6c94e588ac5692a3d2169a9a26dce4a949d1f7d29a2ad864890b6ba4e48e63b516653861a9c839fc2290a892c51e2d))))) (k 6 11 0x10b15554626a78d99d95e93cd46899659dc4262c32665aa4430a95966d9b22d5663654e135a1aeaa3a5e974e5a37d)))))))
(br 158
(br 107
(br 106 (k 5 9 0x14b16f0b14e85c8c99c4c4ca42a7a2ebb13a5b9396251944e66a79738ba62db) (br 148 (k 4 9 0xabe046069f4d5a5754e49ca4eaca63174bcd1) (k 7 15 0x50d1325e8ba4ec334c364c91b264dbc9185b39ca97db688316e54a3c93a5e8bdbd4a2fb395a6b212152aea4adf490aa3355c49cd678624685a95a95b559da8be9926ca739516b6d1066594ea527359d382d5324bf1258df4c925f716a44d6fb6d16a9ad67325f56d6a441a9559c5a742ed39ca8b5b685da0c7752939ac89ca96c334d1f53)))
(br 87 (k 6 12 0x21c95598b329c83518a75d93144d4f6db5428d1336daa56994571ba6d9a22ccdb24ea36aa3c89aac47906c7) (br 82 (k 6 12 0x23253952cb1192a5961a5a21fd27464ad6caac559a35308cb0cab689b66488ca1654a3c4725e83e2c9a94b4d6fb4359cab65a748991e2a44c9166127596c7) (br 97 (br 99 (k 4 6 0x23c834bd432672b256dd) (br 85 (k 5 8 0x41c9d5d44d555659b265302b68ba3ea62699d4b5) (k 7 15 0x1b71358c83cecc6b4ac292a5a927baa72652cc5ed4f48d6306ccd565a6a5f3b4cd43b7943a591353d434ae4e554b59ca3cc6aea5aaaa598db4ad3952d1f531b226b6f545272ed691b65ace6b216b522eb352d6da364ac9b3351d4d29d))) (br 137 (k 7 15 0xd514e6e95a68904b995a4ba735906c92eb332ca15a9321aa2696aa1254a72b69e16a6a98f351ab3b998d52ada27d1355c4aca72d54a52b31c99c3a673119e0b6d54a49d5998e699b6659542accb6c56aa783ecd53b999a25f07da78db1f53b999a269) (k 4 7 0x1336a91e55acd43135565aa5598f2b))))))
(br 154
(br 99
(br 101 (k 4 7 0x16b3e8975ac4c9ca5f27294ff) (br 110 (k 4 9 0x99c4caf3fc3651e97a868fa56c32966da8d0b) (br 74 (k 4 5 0x11f50d2f0c25365264a32a1) (br 71 (k 4 6 0x36d0b34cc318689869324ea4494aa1) (br 65 (k 4 8 0x22c4bd43508cac31433149caf) (br 59 (k 4 8 0x11350d2b1bc116a11f62693ccc55b0e99a24b5) (br 137 (k 5 15 0x95a1c3b308eaa1116a327c9d244972143a95a25cae5899e7d08b50a2447) (k 0 0 0x0))))))))
(br 85
(br 101 (k 6 14 0x214a925cfb1327297c9c1fe262e9275d56213c572747f25d4650d7d5476a2b5192b2652d73252d755471628e5290b0c6896a1fc674ad8653bfc8c9524e94ea5) (k 7 15 0x4b9f49199a3f1349cff45cc3041a446914347cee41a94a592e7d898c8a32250f49d0cb75619074ad1320d5e44d4f4ac8991e95a5e9fd0dfe257394be4ed10d24392298a2e9394a619b20cb750f5a2ad1227f8ea5287d2453b2952799a2e21d1f23d866aa84485fe2b50e2265da1c3fa9452b0db2588989f5aaa7))
(br 127
(k 7 13 0xd915589836e671348519a794b48ece2165db6e573916689976519962e656d2d2b6189fb23815d495ce52119e9e2971348c5d9872b0cf4f35e674d176899461dd96ca8cb58d2352d2b2ed863266ec4ccb48d4b4ada22474b4ad6a5ccb7af6b1ae651c4e672f0c365ae630dae2cd0b5a8cb17c8fa7d5c65a1632cd5518b5599a743)
(br 106
(k 6 11 0x4ac458b64a5391a519518b3699b7131766d8bb3656668abc939ba68a44254b185a464c6262c4955d8b32bc974c5b6d7)
(br 148
(k 8 15 0xa3a9ea9833b199f1322695e7c99a4695ac7594fc89ac66ba634b25685aa645e9661eb235d4f6dd5c4c6561866ba26a13257da6dd4a9a465655399947ba8b53454faba7f0716da78c4aaad2b1ad8ab34fa695383c8444d3b49d4fde94f4af0244d2136d75b68e68c269224adac8a15f48d1a24795425214b516895e046daea53d23b3acaafa9aabdb43495b591d8899b690aeb6d1aeba8ba58e040b512568d3593280a4d15e6facbdb444d653b39)
(br 87 (k 0 0 0x0) (br 169 (k 7 15 0x9da56a5b0c6dc4c69b5d270aa1128cdb4b16188cb0d27116a59b65db5eb21d48534861b5cb32d493b452235cd152a7430d4e30d1224469295b51a26cdb4954e8b46182ed87591876d1a53a47d2b9da4e898ec8f89d6b88ca76b230cbba795741e762ccdb89a4e4908b898b6a1a969991f44cd76da1669976570d7ac850b0ca7348d15282551695b0c44d2b20c536196e51b6d0b34d1e65) (br 183 (br 50 (k 6 10 0xacb5d27139366b220adac318644996539a41c5a253a9489a16989a62de4e3124bb2cd36b90e116350ce4588e3192c36c8b9ca8c9c9126ca349dc9d868f) (br 43 (k 5 9 0x2b2d72daac8d2c31ae68a446894ea5089a95966b94e5b9a65fd4b1a283a8cabc9d868f) (br 36 (k 5 10 0x16d1875912e54976551a45392e549f4448bb4ea329129aa1aaf3b186698911a56d4eb5caba5f27) (br 29 (k 5 7 0xcb3ec4ca735c34912539b2c31596b96d5658630cd29d) (k 8 15 0x464c92a443152b1186d929c46aeaa888d6c84f3651235ca564a321966dc4c89ceca514e69b5e725494f93df48393925ca9bf89cd3d8541cadca852b2cb727cd32ccee44cc329546468892b64f990d36b8a71f62661a4fb50144c9b6b5d272aab21b3595b586564d9464512c52224444ca73ba0e550824489485348831c5191964191661a9c8cb454a9d0c353a4e6c8a92d48544883a339d32b851ae9393b52c6961db4954e99e2d))))) (k 6 12 0xbad2539364c90cb34672b88a75c5b254a3264a944b88b30d9630c6f4791235ca55396669044a32d190890b5d270b314865bc9a6736d1ae939622cd2b224d291)))))))))
(br 110 (k 7 14 0x3fc42dae4e5219d922899fe98b5444cc394e1431cd59887f2de737524e9f9aa22e9ddf5991a2a7bfd89534c707e1492ec4b567249c90db422f3993d6652272b4932d531c8f4a47fa534f98d546a98e7fa621fe6acc69a2634d94a3365) (br 178 (k 5 7 0xd7244a1aecab1fe98b6cd3051a9d4f7f92248c5bb6c8bacdaf4d) (k 8 15 0x273595c45acd1acc849cae2c4ad298ca4b4a52c4c64b49b21f46555672948daa848d556625a5915549c9b379227598cd344869a53632606539d28669a262d6622d26cc869a15e89d354f24397346721ae8537ab4d65a56b46ba274d8ce5435c3f25cd93eb022cca135caa35d9d4a4d232b39365a1605891b35927658932c4b02acc6529aae348b9179885ba1669ce4d9a69312735594849eb38153633852629096a8b8ff44d4e4a9222ce8bce531485ae485a37d25e9f9b2365899c8d744cd91ae89ce69a13244a857d1666b94f559884c64e69d565375095ce626a592e7fa4e1b2af2d5663fd1354d4e25298b6d536b939465a36d))))))))
  · exact (br 86
(br 104
(k 7 14 0x29eab28cd312328e9ecb358a7aaca334d1e28c872be866352d8fae414a46d65114d529a58aca94511d5299cb0c5d63241511aca5250d3fb48db564a59cbfc4f5695660a4b51788951564d908dacce66b2718630e325c8619fe8d18a6d9a669948a9b7a9ec46b24454b45)
(br 154
(br 127 (k 6 13 0x4c5592869fde4a3ca5197348ca52bcdf494d349faa6bea9a1ea5244a33b1232bcab2a6e9499a8695aa6e6953bee64aba9aa9e346dace5399653d5395a8739) (k 7 15 0x5851edb314d908f6db1cbb063ce5b966450f4319ba8b55f6c24f6a2a6842a3505536b22ce8fb6c9cb326cd64ac9a6c7b6ae42972966519c0aa223f615467219252a33751b4b54f4c0d36b2272a5b6c9cb1cb3b6b0c63afa1a5594457242d5642e53312169890555d4b545595b53d95afeb98c32ecd32668590b638935593b2b59863ae53d6586cd4e3f27))
(br 74 (k 7 13 0xc750c2bdb65d94624ccf235a6b92cc6f88d1fd43a591f45d76c31be5d9115c92236d910c49f5295f4515134db69fcc4257451549159a62a78b3a18ee266db50d2b4794eff216599763fd059588f2ce2f27) (br 204 (k 6 10 0xd934d2714b64a0b6d20b8d1174fcdb529273feca566fa0c3113a8a52bcff4c429124aca260a1d6526d) (br 54 (br 224 (k 6 11 0x21cc314a3aa521256282b1c31c9f529113a8d21a652465296156282cac34d8e2bd673f07d295857fa62464a55c95e34d86db) (br 234 (k 5 10 0xa6ac4949a40fe93a33adac96236479464ffb28c745e22a50f214912349315665305) (br 130 (k 4 7 0x18695b4d0b18e8bc9c3fd311a67244a53ad) (k 7 15 0x144794e4b9d6b4245d4dbe84231c9f232c2c5c85a32dbac8d92e622a535a52a9a690d92e75ad0839536fa34927889d4294f29c91214a39124c5144294726528ac6a7319d6ac41a68cae5312bcc33a83fc856d946d342cc53496329)))) (k 6 14 0x3257b6daa636c779f8db32d3e3257b59a2e326a28d0cb47db63191647ea68b8cb18d1f63843bfd670b2568b9fc479964acc745d8648895a0edb31d72d31052951195a2f27))))))
(br 98
(br 150 (k 6 11 0x6d96319364b90d73fdb62cea65967e20aff49d4595a546da862a6a8bfd45958ff5b54549ec283dc4169a6ee54a4cb42588b96a569b8acb2120ad1) (br 166 (br 152 (k 4 10 0x1f77288ae469265a9365291b2d4a534f) (k 6 15 0x4f94b4bd2165969069d1569b8b5a9ab6c365b783342b8932b4c8505a7ae42169eaf034d4581d6836a223ea0ab91a4995e6e20b96da0b814a5199a8b32575334e42ff094b6e9e9aa425c521b0a32d7)) (br 78 (k 6 10 0x464484954141a60a529338da7ae46c8d21a5196a8db344959494f6760ad71055c9214ca5268a32ff12a90971959a28c8bacd5714bc95beadb27) (br 70 (br 190 (k 5 8 0x4a68bad09595a2e6de648b9b77134436a528ca72d889cd2f324c71b35) (br 206 (k 3 6 0x2cab4a42ff51527) (k 7 15 0x4d4d709aa1682d3d72a52bc8296288a6ab2bfc5c8af559ff310ff4bdaa88d14948dbb88d7295a2166b94e5299a8b9265694e6436d122262aaaa26d114979fe954853541572349811fe98e36f25163251653ad))) (k 7 14 0x6da2e95a5494e64bca52b4dc43c96a94a32bca73351294e66a36ee2908d74c44e66ab2a234b1a32f1424e4515a54a6bb6c5464e6baf2b4a5305484da20a1d469445294142f508949d56a6d1686d9666d0b336db29ccd571484d11e86d5c4d14849b6d)))))
(br 106
(br 78 (k 6 15 0x12b47cd12cc958d3a429a9a4994e434a73850fa8913319598bb2cca3539a2ff294598d18586b414bda9e972fb396d9354e646d7) (br 158 (k 7 10 0x1f41eef5614d44fad436c9f5c8876894f4f0b9344a7a796aa51212555e539a212a908db53da28d0faa187573450eea19a24ad5b52d4334c85a5e9accd6727139599214d51731aa2a54d18594b27353273331394bd15b64d4552d646d7) (br 166 (k 7 14 0x2549f31c1be4bae69e8f14f5dd6d515727fcac2a2a2a96db4fd2127d731f12b0f6ee1b26d4389a84f90ebb36d452110b9aa7ebfa87817f890b02ff4655e235911347d2e68a15f7322662b328a51521988b35792b50ca32430b48dfea725ea294f4d53185ab642d61a5a8636d3f2ce664fd172ce46d7) (br 70 (k 7 15 0x1b62e4712bd66459ae6d1664e46da5dae93899acd2342dfe52e8ad116a36b633512b41db61452d57257a627fc8445c992ad72578e26d2633559921605454a94509959a165bbfda245d61216d127264cd5af7d09f253392d46d9a649d3d722cd5e2e495285214d42cd4f295b6d17f8d142c358872652edb415af8d) (br 182 (br 38 (k 3 4 0x1f4d7344a1) (k 6 15 0x1714fcdb2e2c7051ce566639b6c6cd42ed4b14adf6d81bd124ca1c691fe7d51493a0f311274f8fa51932b92bd662628295eb314a9f538ff2bd2768898b6cd1415ae6d)) (k 6 12 0x6fa0e95b6c0ab0b34cb75ca6a4cc88a968bcad359397341e624d5217facc908ff4c5668ba9c515b6d7))))))
(br 130
(br 78 (br 127 (k 4 9 0x5cd8b99accd729ccb50c50d964d5b72b) (br 147 (br 150 (k 1 1 0x12b) (br 158 (k 3 4 0x12b25495dc535) (k 6 15 0x4cc63a42cb1968918e4394a65cac287592654a22e9aa6695a163fb2cc334c95b1d724a93558465cacc35994353daf7d))) (k 7 15 0x34ca5a6a9ee2c99aae8b89ace553534bb9597d47e96a1b0c6594e3650b50cd32dc8d5cd3c85a9e4c8fe468b353ca35b8c7256b332d8777256a186d92ad331d7253a1c619762e5a66fa4432c468fe5bb6c7716ec75c94ea5286254c9b6e9e42eeed7))) (br 70 (k 7 15 0x4ad215a58d2d2accf4a7cb44d6b2b8ada9096a9c9694e71b991a24593e2e56630e428bdbc35d4f8595949c65a5869ae4cb139acace576129eac8b94b64f5329a36e9e16b59619222e54a485351a29acf52d9395e36e62ab166658d14d6862e668a86b353e664d4a1b2cd195bfc9fa969e93fc0a7329) (br 150 (k 5 11 0x32d4a68da4b494a952d489264d90d22f2994a893a54593a9271fd4a5aae431cdb39) (k 6 15 0xd71329519435d294a8d24d1d449cd71ea94939ae1d572b50d922529266da196ab14e6bd4c65b1cff5281121cd657931cd9168ca94db47fa638d429294a9b46b8ff2bc9535ca5368952949b4d))))
(br 78 (k 7 13 0x875ca7294a3448539445726ca52750da5f6423aa52991ae65b2430cd76592ab10b726b2b47d076d88f17c774ad8e0b18b94390a57271214d68695c6495a2e6dc2c5ca359648cd922c26576c990b4d6964d672db6b94e4e5615441b71721cab2c851c5c875c8ab6c87f4cd64166b24cdc46190e32d4691956858fe46c45a2a5) (br 74 (k 7 14 0x324b90df598776b9a28d1296ba4ea2894a348891a995ccf4649632d0a75cd6b2874b22c53cac7f98f236188f2e50637d2648d0b5192d1f48d23e68d2c35cd93451e2b9fe63a5c30d7268b7db607f42d27464da3e92331a908423ccd51146a5ab929c6bbfd76a5) (br 70 (k 7 13 0xaf5c8e21be6be05399a9292e52d3246232642b316655a2c9f0ab1669f5ca8a445fe488ff949ae51b4434a72558ae32dfe0d264b6c9f4784847965a7c5646990b32534da566fab88919866d2638d2166adb5c845c875c9fedb22dae5f5351273fecacaafb3916aa28cb595a4196b27f9a46598613c876788788ae5a2a5) (br 82 (br 150 (k 5 8 0x49c858fe8ca22b913ea7171485b6d729e21e22d1) (br 62 (k 5 8 0x1176b9968b11e48d1942cb75c996db02ae56a1358ee47996c7) (k 7 15 0x4852f28adb232b8b2cd71fe31d6f54c6dd1d23ac8aca7290d7cab33e6a25f2b0d76ccd62260545b88a735cacb226cad30b16fac9b3351c4a8ad2b7c669a372d4ad34d0b6ae772cca73351c71a4849ca43595c4604db35d914874234ae33530a38a6a8cd36fa6d232147aca9a88c2c5beb3191fcda3448b31d8657899a84a3d0e4e18e689b7595f488dc4b1a28db22cd1515ae36c61b2cd135c9b3d))) (k 7 12 0x365915e45c945216857114697ca4978bea472b31d65aca64939866ba8a252939d5355645f4da90a657249cd726cf4485724489ecd65288853a7b21127599ae53cd59231cd7589f427cc76485c9b26d889a32d)))))))))
  · exact (br 98
(br 142
(br 82
(br 84 (k 5 9 0x30ab0ee56526549099a487d27712a3a625ccb4a4d54276e2b087369) (br 92 (k 5 9 0x9d1348b8de585f65388dd0ec43c92a4e9141fdb61e58e4a8627d0cb1ecfb638ee99) (k 7 15 0x3ecb43d6942aa84636c2b8adaa8845b2cfb44cbbaa955b2e64dc8939765f59ca2b28732ad670a87228a2aa65435930a5f9a22c2a2a64bb9694550d248d2ca0fb6daac5354358772b294550b1eb2226c735c45f42acb6e92790abbf8511e51a3ba4e22d3345cab3fc9f5db642ca796f6ae4eac22cab09e47369)))
(br 46
(br 92
(k 7 13 0x29bb92343d2dab50eeccd545996a4f94e2d52a548ea41d696a531508e44cda6658bb2dd2a32c7b33cfb2dd8e12a4e8b23cad45bad2aa91a7d598a12753f591f6538522a56929cf227c951e51a2ce5b8ea46904468e429aa96a5b4c2b3b69565432918e3b8b68c725ecab7e6442b92b7aba94e5427ec2584193ba0f9d5a9554a45231e93ad7221969f0e62d85269acc9546856656c71dd4299)
(br 107
(k 6 12 0x3451341c2d532a4ad254d84ac8f2d4a926c9534509d2647adc8522883994c7741d4233cbb29cb7264f232d6b2916a5396e5dbfc5a5912d482a1a5e36da337)
(br 62
(k 5 11 0x234b51292d4f2429492c892ab1b269a9c95156419762db99627221498f0a6aa3451a992d2a9)
(br 127 (br 47 (k 5 11 0x26e6dafeb359d4f29ccb2669bbeca79a31317707) (br 42 (k 4 6 0x36cd332c3c952b329cb7) (br 37 (k 4 7 0x2865229124689e453b64a9) (br 32 (k 4 11 0xb5cc8aead7125b8ea99125692d329364a9) (br 27 (k 5 10 0x19693cac5394c659dc4a93a5aaaed1177070bb4c8e23c9b2548cb29d4225ec755cbbb38ea87) (br 22 (k 3 5 0xa683a846ce4569) (k 7 15 0x99364a912e53a8463977671a2539d43ecb529d42286b2a48922cca73c8d112a3d49d321dca76c9527314e6d93e265263a96e0f0993656a56549aab22190791ad32389525093e4e8f62dca11251a3f92a176991c479364a924e5494ea11d50e23))))))) (k 7 13 0x17cc75fd6f25668a8683a7c69a66639fc639a265a0ecf1b2ac96b4c9526d8d32ecdb9b839942048323cd658f36e5214e5092ed332cdb2eca94e848cdb958eea11324aacc6daa58e274851d4346b2b49e43468697b643c9b7292a55687)))))
(br 58
(br 131
(k 5 9 0x94956971163fcfc2e4d9398a7278b95a4d9a58d94b87928552d3156af)
(br 151 (k 5 8 0x12b1a323129264a92ada267bec4b8731fe6663916db) (br 161 (k 6 10 0x10b48c5596657da66dd849da1631df65587db1cd36d89536c834f1b22ac6b9e48d4c9452d65254b4413f2769a76559b631cdb919f67703d49cd963972527324b6c294961352b0d768b2b) (br 166 (k 7 15 0x94a85690fb6c712d0b22ae85fc2d1325295972a4bef0a365694a6ca48cfb4fd1357eab2d29654898e5565aeef4a79f6b592b53d475256f2968bca53b4c6bba504d104872346c58e39948b20b5524c9726ca144a4995081d3c8a2551a15c8a24c9b2256d0e15955965345) (br 181 (k 5 11 0x95a4e7db1c95a4e7dcdcccb5254a93451f6ff0d3a7a564cae42d532d4a5ae88a254b12a4ad361) (br 191 (k 6 10 0x29cfb2269b9ae7d94f4f3169ba8a94cac6dafc6c87dd55325565254b4452df6698d393a766f4854d5696452d85a2e32b492a5692e64761) (br 196 (k 5 6 0x5aad2c74dcca91a8bca4235323ed1794ad24b55361) (br 201 (k 6 9 0x44cfb2267dd3ca79f667cac235664f96a54b446d9f6bf1a6918db34ee6344cf23d2b2fe164a54919e992a4aa22cd336daf61) (k 8 15 0x790e77236d4794929b89eca398f4794991a6494a924a523b4adcccb52b08f254ad22a5495a74249c8d1a6539666d93eb91736912dd48ffb4aa6e261555684491b659b643c87224da4a24ed334ac4396f0b36c99a7693a1695da53f948b944c8d22ccf11a67972d31fe54972fb4cd5c1ad7357572a48a4bfd232dd32288ff63cdb94ad24d49a9feb3137919fe9ab4c4699efb1662cd5222cd14fb6eafa726a4ccd145cf62165ca64515c4a3ca51e28a9d972e4a92995a5295c56e4fc53a2eb39714edf69bd847dafd2b11a5ab46af9d)))))))))
(br 40
(k 7 14 0x17caf28e688a4a14ec254fa491173edb65981cd564797c934eda22ad6a4a95e790b5398fa57b64938cf898fa6b8d70cb2ed0e31d226bd647d9778f0bb439236b1c8d1122b3254c7193559764918e5dd9c39d444392e39a852617c49167511f73b284de2cd6f1a337274598e63e942c791859a1665a265f1ae34cb313cee1dd8e4ad443ed8e5dd9c4aa85fe99)
(br 34
(k 7 12 0xa11722e56a14b2221cb950887969640b92097eb50f4b296a444d0c723ce6208d32a9224389a791765b8d32ecf2c8852969f410ab2a48726c9322ecb7244b92bcf2249291564a96a489e4af1fed9388126b2b8972949a2ab2548b92a5d996992bcfa8d)
(br 28
(k 7 13 0x5a92a1687a284b68bfd2ad6b2549613ff1216a3d0b495137325912433ce65a86a1e8952f885439222449a7914216f550b2338e64aad4a11e84a922b516954a2a521a329364997f81cce27f90b291241a6994a5175996a79489291e50e5785992a6d935728d)
(br 22
(k 7 13 0x3eccf2e47d0bb269161ea142a90aa10599cc7b2c85c964194a8592447a1bc6b0fc8242ad4284209223eae5495649a1e8b90ff358ce910915992a7d4c87d6c87d254db248509665796f29564459b668b64e28d)
(br 16
(k 6 15 0x7db6d565a966459264a86a579e44e8fa4d0c41f5564592a5793a490b20f47dcb5911e48d3e879644b52a842cb4549e4b56b87d0d45393a5a954594384aa34468527d124969657299)
(br 10
(br 108 (k 2 3 0x7d27cd1) (k 6 15 0x798b9f64296a3e852508620f3173ec92b90d12ccaf2d4f2249435916b4916668ca445d292bc9389))
(br 76 (br 70 (k 6 12 0x1a65d96e410b34a4ab1e83a16e7d2444a149e4850e61e876478d40bb2089eb327c955c8fa2e4ff488f24d172459223c8fa49) (br 62 (k 7 13 0x2265f11363977672dc34cee6964e7d9232b294a92b08f44a12b63acc9334caa246b324cbb2ac9a29c92790a424f615fd6b4c73214972c4e446396e2a42fa76b32dcab3b8c7a5cbb0a46b7d82928e59125732d) (k 8 15 0x6f2fd132acff35c3b8deb91e964439ae2843ed8e59ae4a96241cc8b5a82fb1c8b1ee64b28508f6b98e398c72e4b2951273ed666984887ab323c1ea549f5a849d66549a6791674a16e5ae64d9c886bbecd332eaa509543c9722a924214a127dae2c8a92ccaa1fe478f2b32ed2210b2d0de478f4a15c9342144d2a5595242fc77c49f65ccb4b24b492012967132d36449c88fb2a8a2a920e66be24b9969656a9d))) (br 196 (k 4 12 0x7d292a6acaae90a3e893295c45ada559092d9) (br 148 (k 5 6 0x22d172d43e85224b2c498decf1fea58de52c6f4890ed1) (br 172 (br 108 (k 3 4 0xf4a122e458fa49) (k 5 15 0x7d03d5592a4b83e9223d0e84a2accf269765c86a5b96a579e432eba22cb72bcfa49)) (k 5 9 0x2bc491f41573345cfb268fab91662adb62bdb2791722493b69))))))))))))))
(br 154
(br 88
(k 6 11 0x1b55d5346d9662ad16ecb329487d2bca59ca343fcafae863c4cafa694b190794e4458cb290a4fa3691ab51134a5a1488f24a552bc8a9b6929a28971e43eaa54b2d)
(br 58
(br 150 (k 5 7 0x6cdb4b596a6cd146d9663c828f45898ca44bc8de538faa514e5aaba6e4fa1f652b9) (br 166 (k 5 7 0x5155d3448c9b48c8ca2d1fe579b2989728d0a246aaa7d) (br 70 (k 6 10 0x492e45ab64a11729ca528cb135d173bd252579726ca33ad093c4cff2be8a168ff46449488fa4a5739d) (br 54 (br 140 (k 0 0 0x0) (k 6 15 0x50ae4914c5890822c8929c94a48972c89523c9714a45150db4c8b722e56bbd172dca53ad05a5c9239d)) (k 4 9 0x3caaa9491928b12464fa1ea635d)))))
(br 148
(k 5 9 0x1671316aff166b922e3e9165988b5ab2caf116cf0821ca8a488fad1)
(br 46 (k 7 13 0x3fc8c8927f9053105daac974e4f28c9f4ac85093e4a967598b8048423cd656a3e84aad742b91b27f9a2172639feba8ffa28dbb9195acb22d8b1228a845c8c69a64451234d94653a29cd10c4d92b228a86daa5) (br 40 (k 6 10 0x6d3264b9772d27632a50495656d2264895f5d4651a0fa4894a57a346da6853a965a790d12d5fe8995e24adb2ed4ad9) (br 34 (k 7 14 0x49104da3eae4710b91b5565295e5a9e4508e2d9aca34369594653a0b94671a4e96b5946ee452cb4a693a9684f92ab93651b7101b5726ca329ce34b546824aab2d4af36ae56d4c4911e6ba1b28ca72549b69a0b26c952a52465a39) (br 28 (k 6 14 0x24471168da539a32d0a722d2536d342adfe57531166972ecb54392222d2545d4a57857a262d4c4a56c8a58c8a2aa7132bc91296720de5a9b429995728d) (br 22 (k 5 9 0xd93448d172082b91f46c9251a54dc40da328fab90e210b651a8c96b59) (br 16 (k 5 7 0x4643d0a93e9732d0594b4d93287a9d0579043d3c8622bc8b1f4928d) (br 172 (k 6 15 0x254677250d349d0af208ca3e9421a2428da16a57e75715e595466ba214b5246da411665594ab08f4f220eb08f39d2bac6a46aad9519172a124889925b28d) (k 6 13 0x1431911ad92a4969423cb320d4329047d0b6de4821eb32790ccc5d251b66f1f572579251a0a63296ab944c3ca95b2c481acb55371)))))))))))
(br 146
(br 88 (k 5 8 0x6f4a54c56d28ab494a23533712728ce545a4b5ae82495f5d46d64ac9452bcd78c9334d) (k 8 15 0x25c72b9157256c734dfe4656154572988bb6ca640a38d4693227f5352c93968998d15852ba59765cee4288423c973a92c2d4b2b1917369a6a9496ada17663ade4b92b1dd775b54f4c5c95a51a234eab92669b712620f2a5b3a509b47d215728c82d45f1f5fe488939a699adaff4c6ba5ca347f9ae5c9b2266ff2e51a3fcd726d3429b9d585758c87a1cc872e51a5aa75325786d28a514db4d28ab6a34a6a3246a754b59))
(br 166
(br 162
(br 88
(k 6 13 0x4d1746d2269499e22ca7258ee1684b1dcfba50a41e6524c94434d4b8994a57a345653b899ae57c652d)
(br 148
(k 5 9 0x117268ba7932aa10d37f83e9f68bd2e2657a34d09472dcff46942d8a652d)
(br 76
(k 7 15 0x29e7dcb42906526a848d13f8582ec977fa3f3f7d9538b917a1a264fcd32ee763fcb0a951395c6452da65d8fb5fd1f50e7e574fb9591797d6454f72698958efb952a626bb6433d5352a2623edb63d47c894f4ada514a3990e6ba27191f48ca748dd09674aeb339)
(br 58
(k 5 8 0x36e323ca5a46e8446953710fa6893f2be323c91a51)
(br 40
(k 5 11 0x6da5da51b76f2ee32d4872564f2a50fa8b89f3454ad9)
(br 46 (k 5 7 0x1b14e4292729593f8c91ba11193ec7d5c9fe1e4a1326b7c654b59) (br 28 (k 5 12 0x1b12b2d10578a4d9459f68bb62ae8d91e6e2ac8d94e5a28d) (br 184 (k 4 7 0x3ed17172d90fa6ca942d1b25091aaed64a9) (br 22 (k 4 6 0x2c88319284d907da2e496c9a28d) (br 16 (k 5 9 0xac9f4550b2651b42e7722a9b2792752d0579e4b92083ed64928d) (br 70 (br 36 (k 1 1 0x117) (k 5 15 0xfa970fc6b7d88baea2e6883a45cd1129e42ec253cc646d36465)) (k 4 6 0xb3192e4793641c49aa1))))))))))))
(br 88 (k 4 7 0x97dec4d3b35ca5312e4989dcae331) (br 148 (k 5 6 0x3fd1316e54b5c5dd4f48a26990a75a47d3a932b9) (br 70 (k 4 6 0x3fcaf244a48f2a5313311f6b898f15d32b9) (k 8 15 0x65275493641f4a72ca66b48216c82154e243eca75c8596c953711fe8999e1b57fa267dde816964910643e9045498e8ca92651e54a11fa7a67893666213413722b8884328fa291044b964495ca64068da25df653919584d9688a3891268f2a54c4d9372b94c8e412ea387d6ca646ca26b4dc4b48e54a4894998914ba8aed58ee3fd13de8af12a972ed4b5294435cff52522989721f54b2a42c24d4ca5ca592fb1528da75)))))
(br 172 (k 6 11 0x4ac771756a22eb5976321444d244211251a990974bc6f1f51734425dfe99469638d0911f5292e4a5a3ec6c4cff2bd1a2575712b4cce54341c2e5322aa85192e965256329fe6b97457a35635d) (br 82 (k 6 11 0x9c9725cc4d14493644a11a29ca36db652d241d2f2ae53ec253e5f530a2bee5ea387fac74b85a4c25caf2edf6a3895d5d6185a0ca79ae9d9ff23b2cb49d) (br 148 (br 150 (k 7 15 0xa7aaab2b5c8d3fd3b6e51368442c538f46d0ee839f4b48b457904ea4ecffb28af46ef42448d7fa7634cdb6ba27a90af1b4578da9118e579f4ea2a4bb1feb790a549d45a468d73fcb0ceecb6d0d320e973a8b746acaa3d141f6ca1a66b12347ec283d7483d1cea2cd1ab9) (k 6 14 0x174176aa990af4987da4f427f96e8d0a12e8dacaaca46b522d48d57d555894f2fd734adaf2577733eae2af935dd85bf8b9d5d961fe89b4cbb2be0f5d0872e4ba5a85a1fecb3451a9d)) (k 5 8 0x8d664aed944c8da5493b3fecb6d2623c846de6da2368a1f6d22d269a32ff1f6d72becb2d))))))))
(br 94
(br 146
(br 99
(br 87 (k 0 0 0x0) (br 74 (k 2 2 0x32499) (k 5 15 0xacababed1d1712d3565a5685c9cfb2948ba567db0c9590b36d2b659f6ff)))
(br 127
(br 105 (k 7 15 0x4d7271f4dd3f49c65966bb09aac2cb254d12ceba2cd2e32cb398cec658a14dc95344b39ddcc586762cd679fa9e9ba0e4792a689436b11f5989d2ada2db2e625d5d4e68ea79474b5394d54d8f961254b33464f0b1a250976345359ca4f33) (k 7 15 0x2eca342c7da5693aa24ac8e4ad6e8c8a39f43e9a53185acc274de8fa84938b9cfd5749d8326a8ca8c93a6a8cace7655d47112b4aa298a6a9cc9e164fe56cb30c8f8af4ad0b26e95ccd575989742d197d8b32bd1e65b6c93a7e3325792b594d54d99b44166bb9d9f63ee7e0b385a5c671cc7f36c4caecfb9983fccd193ed86d7))
(br 85
(k 6 11 0x32c10e891a51965897d6535689b32719649ca18c9b2a527224831b2d128c8a76c97645d1f69b0c85a0eaf)
(br 78
(k 7 14 0xa11a46f34434cb3b0a7a838d3a788fb4cbb2cd2f36cae9b3171a707ac8194b3b0a9e9ea0e69b6b5c51d35659a21bcb76ba44342bbc9d1f5c54da39192442d1a66a37869565b6c30fb4acd1938a728cbb11d4f49e163f8d75b8e2a5)
(br 155
(k 5 11 0xa5ced472866da7e30da7174bd3315f074ac6b96e9dbec2ccd73467727)
(br 176
(k 7 14 0x3442c4b53e8d2389a24ab5d3b0b393a567da2ec31967da946594b61a9e6994f57869c2cdb32cc34bc57a96fb45dae4acd312bac94a649715f68e85a2e9ae4c59da47ddde4e8f16a32cfb9384b96efb1ec4cb2cdb2ecd329693a95ae36d5e65)
(br 50
(k 6 12 0x2dc6c9b465ad52d052b2c95a98cb34da3274c499a86658cb36d4b49cd322e97a8699976659b67d9cea6d71f6af)
(br 169 (br 43 (k 5 8 0x1f68fa62a7a9429e6669a2e3ece6d723e839f6c30a56592a53d196b919598d332d0b4d5a327) (br 36 (k 5 8 0x16d25e9aa2f591874f1873b1423e92a599a26b9595946f4d52327) (br 29 (k 6 9 0x36ccb28d4f2ec6592a32da2699672711749e322ecdba79a22730b45e7a83b5c999a693a56839f634e2ec3) (br 22 (k 5 11 0x894ad196592a4ad664d5a3271a26ca942983a8ca7a68a0ed728e9da2e4b72ab8a6ac3) (br 8 (k 5 13 0x142914c442d594bd0745dae6195d93813190a42953528851acb644692728942c9) (br 15 (k 6 12 0x14b270d13ed074c927449b3591596ba4ec925e8fa4f35186938c321513711f66190b51d2f45d076ba621972b2ccd793df45d93545eb2a790b53d07988d916689464d14ae4fb5) (k 7 15 0x14f23f270aad3cfb5ccd141d3216727449b3591596b88552b2485a5e8fa4f351869386db0c8544dc4959f645d0761868c2d2f45d076b907988b34ac9ab2cd793df44d517ac93334d3fa7865a7e5da2ed34cc65d0d0b0b3a3cae4e11253e5c859b74f41e63b5))))))) (k 5 10 0xc352d4314f50e4ea5a2ecb127284cb99b26a194659c2c449438ca7afb)))))))))
(br 142
(br 99
(k 6 13 0x12d2d45a9f44d07d4296a8927a153b5525694a49d293553a8892656a193895666a0ebb54ad4aa10c9264aa3e8ea95)
(br 148
(k 7 15 0x69a846b9a72d234d11073446d8fad72cf26b396e52d4236cd32662ddf66db44ea52cfb36c7d9b6751a89d29d67284699b67522d5450992aea5a5a42a912c9ba9332ecfb44d4baaa545552d23565659926792a53a14344cf35ccb29c8538837a96712152a254911d5421c46d1f49392b4763c6f3fd0b2dd1214b4a90a711d4551f4325547d1ae69bfcb7148551426d4c822cda891f592b5)
(br 127
(br 154 (k 4 8 0x234a12c2bfa0e48e5e89664a925ed9) (k 7 15 0x54b3375344d9292344a135ccb4c992344fe539b2525992246bb64eb550fa364e2ce844a26cb264db324d9aa8a72ceca851766594e5086cd55a2a50cb344c94493229db2b507daedae59946618b3699a295))
(br 85
(k 5 12 0xa10388fab5296b2d130c52a9216b3544b2cd31244dd55a1966a694ed9196a9)
(br 155
(br 78 (k 6 13 0x4d57529475166508326c241284896b95968d5414355654aa554ea4294ac68146b9a3cd0b3346c283cf44d0d74499295) (br 57 (k 7 13 0x2154b4d42bb7b9195dbbad3611a22ecfb6b94393161899b699a568b8a936df7891b695a4e8b9f77f25693a2e49d5f7ddd41a761599f6539436b32e35ec235cd34cd17b99273eda3431b6a5a767da572f) (k 7 15 0xa9a5a6b575fc83aef752969aa0eb9d0d2f0a527dae4a94e525a36112b2ee0e4d6ae9786db5cb3346c21f24e4297623d2f6b9f6539a39911a1f48d21592548449a96a2252a254b5509a22d0a72a74298ad2b0a5e838519a64f1a74b167272a485478ec2a9f61288a4a8ea4d52f6b9554b5a249)))
(br 57
(k 7 14 0x14f2679734489cf4939867dd0ca1dd489a876b14a4a90b4d0dbcbcbcb487d1a485648cb12ea7448b5324894c8b52946489365a4953610db6b8fb36c77599a250eeab5a5e0ea42a2499b0e6449d439ea9e52d23535a23254926453932892a6c38b0829a8a71ae8f4f4772cccbaa8c932c6a1b4451a42086a899754b4e29aa7a854487122499689422692a9d)
(br 78
(br 197 (k 5 11 0x29ca1254b31ae61922891af070a56c912ac932d1196389063254e5986a2d512525a22692b61) (br 204 (k 4 10 0x2aa5296a99124c91c48913495) (br 211 (k 6 10 0x1f6a5ac2524a93ad54b793264ad4104716ba142694e658e268a94649526caaa9ecd435d126999295) (br 218 (k 5 7 0x1490e248ad46c95264cd4549d46b996688e2a51126999295) (br 225 (k 4 7 0x64ad4851a2a513495152dcab26c92b35) (k 6 15 0x36464ad41c4416ba14659a2a50388938921512324d254b72ac9b3357341a6c2649124c9a249db2aca92e8d543454a4d1592d5126999295))))))
(br 197 (k 6 8 0x1131b67dd2c7f19254a8c68ccd2726a548a951897214a9998fb28cb3938b32a5a63ed1749d555a4aaf169761) (br 204 (k 6 9 0x2769ae4caa8aac6d2c44a92b4993271928507b50d1330cdb6b8d949c4ab25662666dac2a5d548d2d5a36f) (k 8 15 0x2148d32559244a12a46c9522247d5a90a4a8b429cd19a88a3a92a49049cd3aa94a69b4889ac8af28ca5254b329d9256452e2532132b5192cab1b65a48cf224a754d84a4992a585aa25493264eae96141c858fe5b8aa971f75d0fe3ed5e364c95193c4ba66325463d49ede54ed42148d6c95241c858fe5b8aa971f75d1463d2268593ca949f6a0d4448fab52149516955594954d49212a5994ec9264aaaeab2a6b5933adcb2a5289ec9db7bada45a94ab2d2453aa6c3a7))))))))))
(br 150
(br 104 (k 6 12 0x12341c1f77a2d7521f72a34a9e216dad72466ba949aada1fd4ac30975290a5e5235a6ca5aa522f3294666b3b0d94666aa68b6cd4952d65313) (br 89 (br 152 (k 5 12 0x13d1a634cfa2251a489323a8ba38ad48512ba99074adfe9ba5555) (br 52 (k 5 9 0x2bcff30c30c71129448d6da488c95e4fb3520eb0a7b5519285) (k 7 15 0x8509442ad43fe6ab2aaa08f27ce6c93fcaf30d6a42904255335d555214b526a5ab4c42932db32dfe47d61297355546cad4950e28589895264976b9867d0699d49524a564a4b734cb1448490a4b1214958c93291))) (k 8 15 0x1fe9d95e9ba6abb44cfb2ac4d5768986951b248c94a9ab0c579869894acf0974196e4a4a54dd5e464b7276a596141d4d9995f0b29a8c8ee9eac283c4d162553514a2dd2f5392aff26a4aa749aaeaaa88a4892ad4ca44bdf68fcdd76152418fa972f225cfa388eebb13d4d6529babdb61fc1692a98a773328654a6b4b13a5292abb6190b2da98a9a94d544c4cb6526e488fa952da4885daa4b13eaf22a5862976341e9f35276a5ad5a6d7122b6a522daff35d3db285948536922894a47126294cf4649f56a21531aa8ff35ca7a32c315224a0eb0816c8d5492e35449927d252bcad42d712dcaf28ca466a0d6ff0aeba9162245daa549265fe7d0572652944cb56a4fb3b024aa4993e8a72d482d73282146d2ec5d9947223c65692fb49324274392eccaa91f4549c54acb)))
(br 166
(br 154 (br 99 (k 4 10 0x2ae9e7d22c2ab0ca54c4ff2d6a89fe98b2c95) (br 127 (k 6 13 0x32cd109752da248d1347d8699aba332fe5b9234ccdb2ecc36b8d34ce3e4e566508d953e7c30dae508a34ce3e30d9667112549b351) (br 148 (k 4 5 0x1552266269fbd23e899876d18633d5d89a3f59) (br 85 (k 4 9 0x9cb46966d9194e5a7131b33130caf) (k 7 15 0x8ced48fa629da66978d74c61689d4cc49a29ea3247d0b44ea78b2164c53b30d334bd13a995c227538cab24915e989ae89919325394bd234c4a5c4ea66524699a5e899318bdf489861a2685abc42b7aaeccc89986d347d8430caa364c930cd234d6d0d2a9adb39466262ded7154c3346b2488a715265074713454a9d))))) (k 6 14 0x585298594f9188f4a62ed714f5b6468bb0c324a96954a25243294a94e58d31c9519285ba9194a6ab1308511748edeb0977a55288f294ab586cb3b1392aeeab2aab31))
(br 170
(br 154 (br 152 (k 5 8 0x2e6a7cbd070e432d1ebea6e63b24919b689b64a9) (br 137 (k 6 13 0x48cbcb42ac953a7a7b43193b7afe8f95e8c9936857729e9f39122aca460fa48ab252e4d964a99e192d594667e4d4e6baef6114651ccf6995f07) (k 7 15 0x5ddaf5668611e539974f31e4645e6655e6e196a1a9e47a6e63c8e5e34d338f8a997d2f1775983b0c4fc94d5e4648e6655d4b9b8a9a6f234fe5e176cfb725aa748f8394336d338fb5c15f235d923659564e5b64e49cc1e9623f59365294e5571ae2cda30799bfc9c99e2cc45d7669b16d70c74198b54cff36b2e461962f9a37316dc992a68d3d1f35c2facb2ce7268e86662e3574be9727))) (br 148 (k 0 0 0x0) (br 139 (k 4 5 0x3249c9a64f7d2cab499331) (br 178 (k 4 5 0x2632352c4e53191c9cfb) (k 6 15 0x2fb1352ccc9b254a325a4a9b8863d0d61364891a4a92c2d0ce519ca993234c4b89635ed4b89a63532275f)))))
(br 174
(br 154 (br 152 (k 4 9 0x19489509925ad64a9286d90cb5d4b1549b379) (br 172 (k 5 9 0x11326f1726f1f3fc7fa6f27272a1e5ca18a19c8ac4de87630655092ac7) (br 72 (k 5 12 0x275615f51224e24b11446916a50afb291299cde4bb8b34aada32caf288955e56319) (k 7 15 0x1631915ec94e4195121486d5a942084a123492194b50c4ceac4a19c8a2234a12d6521ff075dc7f944b18caf24ed27649f44e4ca148a25095228652648bbb27890ca50b82cece72a6923235d3b44d27a99235cca7aaf19b082a8d2d72325ab0d3a1395ac4cc32bd562d4c99486cad49ce45197f98f6d)))) (k 5 11 0xd74ecaf5b43126cad27d155315a8c936531badc44292a648234b7449427d5aca46ba4e9da6365))
(br 178
(k 7 12 0x13747d070a7458d3196d635ca72cd7649cff27ea7ca5316598f23262a78d74c6464e6c6b5b6ca7a2e938a8ef57d5b6c22aed645d1f9cceca7939489794e4d92a58d5293f53eda98c2c5ad07a7a6f4b2762d58654d376b94f41c9aa0ec316f47a52d7b68c31424a9a3272a69b956b0cec54cc347b5d4a54cab41cd94e6633d)
(br 154
(br 104
(k 7 14 0x14a144d2468b56972a6957d2d42acca5a9f45aa451389764a8ac3b92db7905aae6c8db712a996dbe8a5654911f6f2b08c6afa651f7733917db0a7abc883aeaa1a72b0af2b52869edf6db2904f9a46b4e4cf2744aadad92251a1a659b65290fa895ad6453c42ec5395e45bc85abe86da9e87325c9d216b319)
(br 107
(br 155 (k 4 7 0x58461c653d53d4b55d2f) (br 127 (k 4 6 0xa8d3ca5b0c50961beccc25d394497f949b2b5) (br 148 (k 5 11 0x14f52ca7af24e5276f5796856a64afb6d16d5e4955aa445e5426496b59) (br 78 (k 6 15 0x45cc31194fd2f41d7944d168b98653e7c24f7d6f55932959ce92bb91b645a2e6199cb0af297d4444992b5) (k 5 9 0x36cc32328fa8648d27ab94b83a7247d4f29c9c9b269ad4cb5329e6196a30c8b34caf49d1f61)))))
(br 83 (k 6 14 0x4cc6592e55267591a49ca0f4b0bb65bfc5ad0799a967f9767d1ff3107d9ca326ca9452abc28c7f25d512951965b0c5d894ccc8b11e8fa8e2616a44accbb28d5ec9116262a38995e2bd86cf) (br 89 (k 6 9 0x23e98a6e9ec9c45c83ad51e2daafd863e4fc4c24e2ba3d29649b2af0d35aa32ff09799a96578976584aa7ab5465b2c3) (br 87 (k 0 0 0x0) (br 74 (k 3 3 0x324ac99329) (br 71 (k 6 15 0xff14a8b0a455c5c53e7244b3a8ca0e9eb0c6d9bc44a0ecea7ab50225293256a378b561db45a836149fe379947da78a5192b50a5171bcc3674449f6c23fcc38ca7a4f662cb) (k 8 15 0x30e32949925a9accf0ff30d3d50e324f51a5a9c44596a52a4e7f994acafaa88a1c4ccb263070ffacc673ae696b2868994ca19dc89c66da20f133fc44d31439fe52a2c529bd1732833d8789295194a67a4a56aa11529c82ad64518ca5247c9cc4d8e64858976692a446833292d4c9659f493a626186b33d134ec1a952649573149cb68de49cfa989d455a95428307d50e268fa0e1b5065d43d1b4ea44cff3296a1165a8fb1316a8ca4455cc45abfc4e9fe5ab0d9689))))))))
(br 148 (k 4 9 0xd730c15653a24a11c4fa112389927ddaad495) (k 7 15 0xc74dc98d4c4a90a5aa6317049eef6154d3727531cacec6396218f2725caa9893a0a74e9a499324a146491a6eb095663e954a1b29ca645bcab06676a9a476d3126c8b098fa5649f44c992a54c4ca9235beda324d993a63b55a891a8ed72be58e465ae8f2714948e4eb79539cc4c91a2ea8cc6eb7d10a649b244842b24a152863c8d374cd2b3ed075ad5f297532c33b42d6a0c7a1a6f2341d6157d5342eeb71))))))))))
(br 90
(br 146
(br 154 (k 6 13 0x1723cdc4478ca9b98e30d3ac90e4649446392a6b93ab10b92acd930d3aa5162529b4255722cc8b658bf678a522415431ac8ea1cae5a264a3483992939b33d) (br 172 (k 7 12 0x599a642d6db2a6426441b2944b29f449d171ff6d50cd34c845b2cd73edf4c28c754dfe95aee8b9629d1620a359a644ca2d962e59e68a3432cd7be887b287d8fa3c8d649acd1a29cd74eb244f863db50b2dc713e8c946842e4e46b2c5b5964f97e932fa6ca8cab30d3aa5) (br 100 (k 7 15 0x9e8fab329c9d9fe3659d9390b3feda5b4aaa292d98df4bea8a4ef1424e4b9f6fa1f48552e5bb900eb4ab6df4fa2db5d2a87d9877d4b53d6154fa289de282ba10c73e84b94e7da2eb43fc939fe7d1124ccc54559a3411acb42d165393e63a942fa552953d5b4fa9691b65) (k 5 11 0x85cf44d0e27d2163896f2d2340b2a291ecb4593e32d8e449325b672b1))))
(br 150
(br 75
(br 91 (k 0 0 0x0) (k 7 15 0x58457649164f92a68a3434468a363a64d444c9a2344d94694a2ccc764963431a24697223473350af4fd666b9263d9165d49d9175789a567fa5e50cb17d98c9491a5894a710c94f566538b36b8b32e48b35cab839970b))
(br 66
(k 5 10 0x116b89629a966d71163fb2cd11352e4ea4a4b74c94a116cb58b1c42d3522c8d59996c9)
(br 57 (br 201 (k 6 13 0x4cb4cfb30ca31f685b5c49a9cbf19e23ad323471659f64a8b7325ae5fa2c16ea322d0b2c5ae649a69f132468d99a8ff4bd0711e7f93e95c2d92b3072288be96ea3c76522e5695254ad1) (br 183 (br 91 (k 1 1 0xc3) (k 6 15 0x3ec6597e679b25c93e68a868d0c34cd3f2bd1b5f11b51246618c93651b351926398655996295a27f11a5894a710a5a24c2d26aea1864acc8b83929295a30b)) (br 219 (k 6 12 0x42cc32acfb35cbf32c69a8685a3eb30a2d11a2af1626497ec71a26590b1c56650d351c50b63a7e2c2a1ea4715e4c3345a74b) (k 8 15 0x32485acc7727c57b4485a2c2cd92659a3331b22186f27d4f3fccfab8c34753523b292c75627853a54cb344fe26b572570747c95d873e23f07166671fec6d313258992c7216585712e25f772d9225a9132d0d24a4aa2b08d9b2e263a2654958889986b335ccb648b1312a8b247914ad91b3792e2b99a90b33d230fa8ed84c4d0d2f94d2c584c7648ba28859b24b91451a474b94c8c95e4b99a9622e6522623e94aaab245f5a685949aac74469626494a295b2bc973354a697c9)))) (br 174 (k 6 10 0x17264c1cdab0b610b99ab6b430d35b58954489a3f35b08b731d5f2569ec2c85cd6ae2571d51d2342d354a60e14571234992c6864f) (br 201 (k 7 13 0x28c7da1635e7e8b26ecba92979f75711a389a66ba162d90b998ab30cd742cfe42c5f92a689fd460ab30cfe389f646a168b1924be6a48e8646a16a3129476c22ccd183a86d32793535d0b50c858ac41d4327b4c334b) (k 7 15 0x2cc89a7abcad69bb2ea4a5e7d8cb2ccd1b18fb9fa8c91956679862cca727d9268abc6195665b1c4bd07af8b28c638c74c9a89079a91d2c5234a5554d68616264c1e162868399da644c4be3a64d448ea4694d0c89a0f35162529c464a342ccd183a870b129476c22ccd18391d4a535a1b4c9e55d1f41d1320f350ab83c2ca2aab4310750c9eabb4c334b))))))
(br 158
(br 156 (k 0 0 0x0) (br 142 (br 147 (k 6 11 0xc95144ceee658a5af7896a4c3af6a5acb492e646b4d842e529527422537569555b48fbbbd5cb893f9494a4c8994a7122cccb6494b215b343) (br 183 (k 5 12 0x5d5435ad370aba8cfb31cabbba62b4c4c3ee86bfaeab5c8c46a6b1715707) (br 165 (br 176 (k 3 4 0x28aaac1d69) (k 6 15 0x5c8c7b895fbea6aaaa5268555a2d0c94b3234d9d6669250c8567742a2a6ab29a1aaadade90b34c9d5b555b4a635726a14b71265725589936549a2a6f07)) (k 6 11 0x196c7177216525c9561325ca523e993434fd8e22eb328d232acfb18ecb12b3eeeeb4a476141f6e97)))) (k 6 14 0x6b92ab1024211b43927468a3422c9b98eb329c9fb2cfa5297d194c798b24790af448f2508688c485284fa5756f49edb292763a88d1d6e211ab28425519439174a17241cdc652b9192d9)))
(br 162
(k 8 15 0x2c495174c91b23cae2948721966b9f495589937d272949926c972688b33252a344c93e93a8d262619a15c8b1286725e6525e5396c9936d1b220f794e742366e20f27daca5256432873394a56264d741c9b2a4a52ac9594a4d95253236549528b332d922e4bea6eb2e85492c2958b93651b592e632e565f977b08d38396e992c2a488dac8145991e0759653b273a192acb4283df5915879a5852b3448d0cb2e8ea3451b490a4284ea6894a46b64084ba468eab91ae468ea68ca4659934fda15998ec93e84ad3facb42b910753c7329524699862b92624d3f15d8e34d0b67a6434d72598b968a344b9ae59b252a50c5ad97273fc7fa7e29e67d0d615ae4ed31494a64e9ba5e2df42fb17e94c4eab1d)
(br 142
(br 74
(br 100 (k 5 8 0x22477226459a7614bd071293fcc744926b32266b8d344c89439feb792ea7) (br 70 (k 3 4 0x935c966d3) (br 76 (k 5 7 0x7f2dd0b20e6b2165bb1c51a4e85b3c1dd722e4d61ccfe2e59ed3) (br 148 (k 4 9 0xa5a4e50aea5d6bab4aca41eaa39) (br 164 (k 0 0 0x0) (k 6 15 0x14f14d2b09369869b3ab290a390753528491216075a69a8c467a2ece966b23447741f424d4310e442b9))))))
(br 62
(br 100 (k 5 7 0x4b94e97a2c22ec27fa52cb1262352e42d27236527faccc7) (br 70 (k 4 8 0xff5983d155a2892e47907f3cb4cd9) (br 82 (k 4 9 0x1a2591e4d918f0b4d47f2dc71) (br 40 (k 3 5 0x14e3a964790ead9) (k 6 15 0x1426b94e0d13f8a6ab25cb335ca72cd654918e68ae4488e23c96e6b9a329172d902e3274d50b59b1cd1448a1344ff6c972344b9108891c65275)))))
(br 170 (k 8 15 0xd741c29e67c9e8698a7e52cc755c686969fc9e5e4fdfe4d60ecb0cb35e4e9fa6e7f8a4ad264d2e0ed31962d6b4d2d7b25264ad2cb0f6a3938cb31cd95591731d6153d8649d61698b334dff331a2649ae6798e34507698d761868d8468bfc68ae44c94ac765c8c6989ba9f574d494c1c9ba6b614585f2bcbf598d34f9612fcb763c4c53d1752d2752537346ae9492725c850d193aa34b9783466f2757ccc992b4d454b4bec227caca52a4abad131e86fb) (br 182 (br 99 (k 6 13 0x1491295456595a662de629aa7f575d457d3f6d4b3246cb958fb2ac94b2e9e574a568d0c2ccd132e8652696baaca9ad8449cff6595661a572f) (k 8 15 0x65afcd714e659564ea24225fe9493aa10e2448b96c9ae57d3f3fda62527f87a42a2592b320e0f6c25996f585354e87532a997f9565c9647fa52b08c92fcd935d663fc94a2d3f6593fba8cb33cd9979614ae8663055a5343526e6cb9a634e5630e0e5f8bf41c97a669fa6a93bfc93a7442ca4ab459b449cff4bd076b9f65397e508cb34c510ff69a6469a34c9599dc44e9e958d73252934cab53d2ba197eb587fb5ca72fc6bae6c225caf4fe0e9f13a14a57a5693a5eab3fdb215647d64f22c27f9d512226922be678da4e91a52d65721d4d2a349dd9652d1)) (br 230 (k 5 8 0x545312c3492a2b0993350b9a8a624dd43aca92b4993a5) (br 206 (k 7 14 0x3fcc713b488f2b926e2fec2584d97f8772cc89584bf638c75ca643fcc7525614c9445ca34449fe6394e65b2450c7fd86b210b42527125c5a14c4a8e25692d361524ea56549364a249d432aea1d450716761524b74c8b3172d1468ff31d921d03ca64892145a3fcb9368b94687fac28b2acb90c927b42b31612dd3264b1c3a05) (br 100 (k 4 5 0x224939a6b32964ba9ccb) (k 7 15 0x564acac3295c8b2a4a446d2525c98e79059ac842439729d0b2bb98eb08a1a574925307586ba31d5dd29614bc5621637964891546d1e90bb796155c2b50cb0b4d0ba587f19683c2cb74ba644898e4e8b332cbf28532510f21e4e2a5))))))))
(br 174 (k 7 13 0x2e5754e41c91ab69b251107234838e573792c24c5b37111abe832afab09f43eada4aa349d449b3890b32bc9f5c8fa50d2a4ed64328da4e8893e844db4951f51b29044a2cc74c5964a9ae5fac450d6141d665389d1f5ae20eb329d5ec9) (br 182 (br 54 (k 5 8 0x34cab09d659ae5f9428b2e422db269885469534a592b3) (br 70 (k 5 11 0x5584bae4891e59644c9f69946d13246597e8b0f294913449275c95e61929225a623c574a592b3) (br 46 (k 3 4 0x1729d4a4b1) (k 6 15 0x328a2b894238b6559244292e489031d13895e4b93a8a27d1124eca4295966b9666393ec90e2324c735cfab1)))) (k 7 14 0x658ee83b245d244b114a2e4a5b89124e4fa4c5614e4a536712276521c822d964a9ae7d588a5226bba62839f592625290e44aac4ba294b114a7d36df459916688b929458a4531aa864acc8b2e4d13e8b32fcd14a8a51c49117248e753a8d))))))))
(br 142
(br 74
(br 78 (k 8 15 0xf443cb42dc6b88e87548ab29092a4843b5e5a12652639a389172a11a69aaaa256594a4b9509a35913b4a43f5b93e4a517518a58b24114b16482a926a3ecb24526a369072c884b0a969a8544b9768925a5d9254e10e3e9dd3d0932b063070d683a5659508875fb249483fa4ec314e4f976870d325d0b1ec8b5398e5d9f4fb14683b5cbf64944b8b12296c4926525081eca42fe5a4928552625492c9894a4a275) (k 7 11 0x1febb27cbf29c91a5e7da86264a9478bb44d0b3ed7222cbb42cfb7fb5c398a3479173ed5926572cf22695946859f65097ec701ea4e5d1b4751c88d5547dac9911cd7d4b5323432d555491c49962552d1))
(br 70
(br 82 (k 7 14 0x22d895a41d0d44d1f420c8f3fc823eb243911e228faa904bb2cd94f820b2c7d5489acccbb6dae483a8a1f4a23fd921cc8f3fc721f4d236c9f1b4695ca8415edb7d8cf3789ecc62ebf24ea5b52c4917d2a6a5855927fa9a288f1dc7d1a5b236472086a5a6a1eccc2686d34c9c9712e415c95550c8f1f47d91e3e9a4b0b52c48e552d1) (k 7 15 0xd128435a863b91e50934508d469a867da275504ca44c326882688d91a8c39e8b49926cd445997c492dc37a86aa551a66c9a29e845da6b92fcd90ff48c6f4c8626c8a254b4471286aa750997f9724388b9f6b96d8b96c992851b236489173992a468d64c9aa94341cb3166c322cd1b68c92e67b35))
(br 66
(br 82 (k 6 12 0x3fcbf23ccb29c968f2b91b23c972a11c45097237879324b92a5f6614a8d54a18b9165391436d72c49521f645964a164ec454a2e659722e542539f4638da2dd166e47d6255299) (br 100 (k 4 7 0x7f8db24cbb43afc5494226639a2c935b92ed7) (br 76 (k 5 11 0x1ae6cc9c7f16d93927a88aa3f96e564b71fdae6c95355185c4a532d) (br 58 (k 4 8 0x17e5994e639a52925a548b250ae4d9) (k 7 15 0x36cfa53ca7b69a43ed175c94e21d966be14136522eb6d2c2a69f4d395053e14d2451122c8939955d6a25bda45b9b729364d203d3e9a6b232cdb35cd922d54b8b0a1a6ab911525ca522fcb929c5f9125c9f6d734cb4aca8449c4794e388c736cfb69348539a5b20e23ea5a639a65251)))))
(br 82
(br 84 (k 7 15 0x2dcbb3e8e23ba745d8ee38bfc5b53d13555d889d4b464934694c8da4184f17cff2ecfa38b2c3ecda1a53a4c8aa18e9d1b4b212ea3b2cc72dc7f3e8e28f13a229322a8f22c83a268e2bf117aa86d1d4aaaca7db4b521a5656e4f21f65ab913d54712d486d1f585a49a913ab0a8b499683d07a96d26aad1) (br 56 (k 6 14 0x5f6893e679b6beace5b8cb35cdb344d3550d2a14b433d3e2fca16d855a9b2d68d246d93e539ae79) (br 91 (k 5 8 0x10b2ac4797e5383d555a2731165f9a32703a8f52d688db50a5cbb) (k 8 15 0x18ec9364d10aa6c861956a12e4264aacb638da192fb1f6cb2ed3e2b2a4a56cb324fb1e4d745965514d915f565654c8720a8d25c9b248d43366935568c9cd88fa4c9171b6fb41d422851e1768b22e7db6c9f6b8c71b4bb22e7db6d7e27d4e364694d44cd325c9b3555f436499526267dcb5a27f1727f91e324b93653a28495b2c45e9693afd8e1736d1353d3685d92f1722efb6d8a7a0e8f256b5a0ea117664a0e67a9d1622d6f144545b2d4a8ea4cb5a30b))))
(br 154 (k 7 13 0x14e37986284fac91436cada7058534355ac8618fac2c5caeadac2ced92450c9229b2510acb32452a6aa968a25d4f44b4368fac9c4859dcb426c972326b2b88a2351422ae4598668d55855b4aad45b2172d9ccb12069164110554296e255275) (br 58 (br 162 (k 5 11 0x2e599364a58e2a88b954cb53d14f45d511c5b29e9729487d34a8457585555b2cca5251) (br 194 (k 5 8 0x1c4a15a44cda63895252cd34bcab30c54bee4f55) (br 202 (k 6 10 0x5f5915a4968514a5436d16db48a3611b25f532350b90c542c88a33d2eeb08a72852e1b34357c7d92eb71c6de50d07586ba2e4d1164348b2a1548fb35cbf2864f55) (br 218 (k 5 13 0x348d94c952534bf0d307345b926599a4d55912ead0a92c4cb46a4d2aa8b22fdb2a4b12a12aa51) (k 7 15 0x83ea56d584fa208e32d6445492e93da41f4d2389b218a844b5b2511b24c8d41a693952b925254a84a7a786dd0cab3ed6b5345c94e4a543732524cd84ee3ecc73645bb6d7e25f7d323696e4d9144994a60e2e4592a454973292645168d54508a22e5b1666aa689333d))))) (k 7 13 0x14950b22694b45126420e5fa852d3493235c8f164a14acbf64aa450afa28992aad444a55927a69508bf2844c8d4285526d98e7d6484996e50ca55910e1146f27c7b8b8b7539f66903d9c4d2510d1939a649cd31e96e20f495485f12567544a2991524496e32d4230cfb28d4e2a4db5fb26aa55)))))))
(br 166
(br 165 (k 6 14 0x648f25cdb63e8d5ed5122f430d2714d45cabe38a86fb26227d7b5bd615b5ad686b2d49b2b4c2d2b) (br 93 (k 5 8 0x1431ae4cd968b03eb64d75c9fe9517e538ff65873679b29f0ee41af6ab90b45dae1ac3f4c57edb) (br 183 (k 5 8 0x15e63c2d2f3fd1722ec313a32cc73988d2dc7a11a5ba2d1731d0afb) (br 66 (k 5 7 0x27cc717236cd122e66464c93667e2624d2758f93) (br 39 (k 4 7 0x42d2b03d55c9dc9b1caf2573f) (br 30 (k 4 8 0x1fe6d9a29722c4696f333273f16ec7) (br 21 (k 4 7 0x2693b931fe7dccd7b2bc7da2f3f) (k 6 15 0x42c7fccc8b4fc1b24da28aac71ae197191a4993668ac691931d333253a9e8712de5a254c71c4b73e8d14688d11663a752de4a5c3fc64cb58d1b2257193649963a7f452688596e38d14fa19))))))))
(br 172 (br 78 (k 5 11 0x1355dc659769ac9d2b41c9da72469723293264a326cc2c32cc393a568391723248a1cab859b37d) (k 7 15 0x12724e95d0c0ec2cb72ea64d07a28db191c4cb1565caea3b8fb23ccb63885a6b531b6ab1196d9a2b936db4688852ecdb5c8db558d13684f956cb2fc9536cd1464938fa2ed2736ae46597e4a9e43e8f2c91966d9a2550f6fa8d)) (br 154 (k 7 15 0xb9364d09631917d6b9926399631ccb3271a7d09d9ffb95c442884415c8d22e4f28c9922e51933cd1326fa8d05c4636d6496d08dbece4d25f6f25f48d11a695ca326c8bfcec6c9925ca336dde93b325792e4d9c6a7429f0b49d928c9b33d) (k 8 14 0x5a48d0ffb6aa232c8f254a14688d2a8c74f64e24f755144598e4ee162ec9931c758c86d89a4fb5ca73fa74238a11e4e6659f46b996a1a332d13e6d916418fa4792a0d28cd15428dbeb2483a32388851dc42b1d8d093e650b4c9726c85eea6a7ced518ca726db6868677194e4c91319c85d9864b9a2395c57264e341c96264df51a25685e4c852bc98a9ebb4fcc72176f276a7d2e5a51cc18fbb986d4b586a9cee7b65))))))))
  · exact (br 153
(br 156
(br 130 (br 94 (k 4 6 0x1134642de2692a32a715eb3) (k 6 15 0x45d254652b3748d5353d119c29ba46a7aa693de09b418a69a87173ed254657231e9e9d98631d6f2bc1f75963a774f29f2b898c77fd74a2a7625e50a746d28add236269295d5361618f134bdff35)) (br 146 (k 5 9 0x95a9428cdb85a46acaf42f6168fb55951ae8fa5691a3335) (br 110 (k 6 13 0x2268b846c4d2334846c4c246268fa46a34bd7b3513554d5d4ad074f52345d7b5908d89a5691a2e62a645ea2f4d2ea5a857dfeab535179a98b11) (br 158 (k 3 5 0x45c34e2f1346511) (br 94 (k 6 11 0x1551ae11ea1d655a1aa7fa5685db55d5a87fa9e2355f130b389c2d2f48efa35cb3189acb4523aa84795f134be3335) (k 7 15 0x1a31152489a462237d464a14e8626fb132bd3b56913444caa5f7db69592fa69ae857b125cab45ca34a2abf5d25e91df489a5685db4568894eb5aaec4446a956b350b547d2f3fd234666b5505c9af1f42d234457d9aad2aad34be89dabf6d1133fd5f446da9d9a91f45d2b16ad6b12bea4735ae85f5b73b5655308d89cd52f48d19aa8a12344ac6d46c7d2326e95c5e9ad5))))))
(br 93
(br 94
(k 5 8 0x1aea9ac2731059b99456aac4c63e85a3a82bfc579fe7d922d5)
(br 89 (k 5 15 0x8ba5e8f98a4c8fad541457374ad0996aabc9113e10e9327daa3552a2142ea7a96a54c582ae4d7) (br 109 (k 6 14 0x2aca35c8c55088756c7c2951d2e4c38fa467711f4450b98a0a8c8af9aa7a96a4a3548d8e91d4955a1aa88a0a858ab8ebfd8abf) (br 139 (br 106 (k 3 4 0xbf2e49ecc45c9071d) (br 142 (k 3 5 0xab2e5371b45faae9f) (k 6 15 0x4d5114be9ab91949a8216699752a52a7a27d674f51ab92be8a4653d9d91f2bd87052b4514ab27d5e619aedd))) (br 79 (br 110 (k 0 0 0x0) (k 7 15 0xd51aa2fd4b628b98286d4b463850da9ee643165a5925a929aabea7a9523a85a47712464ad0b8ed9c314a14690a4a88d6ad7482a762571147d237fd4c284b94763e8591d2944691296a56abc15ff3525b49)) (k 6 10 0x14a5c9ab1f42c82bfc8e9057f9862174d1ff052652a3fc49a0a952c8ff24b07318d554c83bfcb9369312e507474ef2b))))))
(br 75
(br 139 (k 7 13 0xb328cdb34c52a9a4d519829aa5667ab90d34e8ea2e51a1c48d5a88d5288f1c55f23464a23196e97ac325eb3891ad92f8fa0f3b069d14b958557af8afcf94922335b7846c14ad314dd2f65e4163f1327a6ecc447a3e538db18e5e91f5f17aaf15e9f14f3f2b264a6b1fa1839a3c5cabcb9d7d3f16695a7eae2bf2b2baafd0cb7d6c69c7e9a2e268d0cbd27aadcd49ac64519b68d3165f1d) (br 131 (k 5 12 0xd72b2919253753d4c6a67f9aabd1bb494fc4b52582ab252e22d11664958669a272b) (br 133 (k 7 11 0xbd31c31cbd8292a2b45f6dcac25656a1a0c98a764ad237f95e5cbec21c915cd2b8e85f57c9f23d723548f2e55eb31b66395f3fd4fa192b54559526ae167352e54537559b0c4c1fe57af49f458bd2e5a649966d7) (br 137 (br 176 (k 6 15 0x5e90a60595565454a8856491a4e95a529723248d2e4a52dd6b350a5514b99a85ccd4c99d8dd2f65f2d26b3d) (k 8 14 0x15e8f9fed12cc559f6c7166c98f65796edb1fe63a7b2b18e6da8aaf863d3d470896dd7d1e2f4b336d5e2f4c718adb1595166ad17f8772f4b331e3ea4d0c4169e57a3e7f95d59d494f6b2afa8e5750518f2d4f6238923e2f4dbafab22f4d18294f5bd5f7f8fba38c51b659a7ab7464d388dd463949b7972af95e345497fd5c2beb8cb5455653d688c52f5b656c598c72cd56285b79314fc9b6296f24aaa7a96a8b6f0c72cd566de066a16eaaa329e98ebd316932f)) (k 8 15 0x4bd676716697e5c7716661a0c9795f5b53ca58e6d70b94c4d752d66459562f42760a5a9928e9c43b97a45a3459946b7618479aa3ea6b1d12a63ae48297ac335da71f23a5c94a28688c154b5595f4656150cb761cac3448d2dc8298a5e9aab0b4e3e6b94e31c4d63e6bb4e220f2ab047c45570520aa59871f2565628635ab71d4152d15a6a94350cadb614645c7cc329e46ff096a8a6bc454962a4692911318e21b6688d146c46862f4af35e32fb)))))
(br 66
(br 105
(br 165 (k 6 10 0x57cff13e7f889a3c899ff575ad070fe7ca793e7f91f13f4f3fc83edc0e41c7fd5d178711e3fd563454e3fd176f2265c9fec7) (br 183 (k 5 7 0x8290f1d14e3790747ae483a3ed7286538a747c4c2f5565b93e6ba0eff) (br 219 (k 6 10 0x5f49445d2323d0f1d4c491ab65863f3b23a9eb5c4d55f479318fc4c44d0b445239aa621b71f35d138ea0aff) (br 228 (k 5 11 0x47c8f21eb29da9eb90d52e5b643a0a9ec7457d1e1fa9e4c63f1311e5cb5c9a8ad8ea62ff) (br 237 (k 6 15 0x1b68baac47acc7f90e9f17243a267f91f4ad0b48d17a69133fd4dc489f3fed61bc68a3c9f35cff88853c7d2b48e4a83e7c14e5f5b57758c8753d1d5c8a75ae76989ae7fcfc21e3a9894f899fec7) (k 7 14 0x3569ab695a9eae44edb69ea0a45d2357c8f43c7431cbd255354793da78b98fc4c5e98a8eb5c88a469888f3153f35e3a82bfcafa9e2ac957f8ff4f8255728ea266bc7c8bd7c9f3ff3e57c9f3feae20b1d26e8fa5683ae49db5cff9f91d2e51316e89bfd8f5d))))))
(br 99
(k 7 15 0x20a56a1d6629ed98e65b8671f6da4621c738590b2f4fb1d097aac932dcbd398b32ac9d2b4bd438ad2f4fb1322285a468996e14cbf1dd56499f6ff13e5b9567d86d2b4fb4792668a944396e49a4631626418c5599f6b9)
(br 51
(br 69 (k 5 11 0xd14ad7e2ccd22f91f130bf284ad21d565bbfc7d294d7) (br 73 (k 0 0 0x0) (k 6 15 0x8e96e5cafc10e9f2649d48e3a838955c9aeb30c9265665bc4c17c6f27d665ba9e7fc2c35a0c2cd7e6bbec5c91f4bd668b8774f97aab)))
(br 45
(k 7 14 0xfb4648d1238c91a85dac8f4bd070d741d66b72a69b9fe41d2f6c7aa5ac8d42cb741eba5779227c6f1f65bafc6dbfc6d9f71f4bf6e1726bacd1324cab42cfbc08dc59a26419267da162cd17559253754d475b124a8eda45cac2a99ff81e48db3ed0b23e8baaf6e44c9342cfb2ac3e1b67118c47a0ec52350ba5e1c48d0745d668589f2ddb62cdf76f09f6b94e5b88f21ca5559668b)
(br 33
(br 171 (k 4 9 0x8e9ae5caccff48c59c2cfb13edb) (k 8 15 0x4ec5ccacdb1ae5ba9e7fc2c7b24c5ba5eab3ec8390e3ec4b21dfe528fa2ccfb6ba2c54d663d926559f654d3726aff4593b5853754cffbd911585254bd07ccf24478a72ac9f3fed62ad0b48cff5b91348e5e83edc2ad1e44d1fb5a5e83d2c2ca6a375a25e892b45352f77ad88ff35ea211c7b41d2f3691942c46abe85dac7b1727fadd07ae82acff5b8a63da0f5de49254d4b8a6a689e4a9a568bae29a9a34523e7fa5f690733fd6e47ca63da8683d776e36c7b29c832acfb23eb30bf2ddb67d95659a2f02370b935d66499f61564fdad2f2ddb614e5bbfc871f4a520e47b5d1622652a3ad50e66523cab2e489973610db9aa3a98bff9229497a1c7d35c2dc8fafa0e2ae3e36dfe2ce5e73db897accfb24c5bb6c479ae5ba0e8b0f8fb2266b972b32ac59b6e9787))
(br 27 (br 57 (br 183 (k 4 8 0x5f93e9da16b32ac5590b4f96edb1b6a19a2fb) (k 7 15 0x4f96edb48cfb42cb31ae3edfe42cc5467aa29cb327cda3fc79d88db4ad17254d129a8ecd68b9f0c55992655a1617cfb298f627d53226db5ba5e838919feb714c7db5e8fd0c8bcbd07c3e0444db67d89f59d5c7d91748d073ed7e45c6da7c8b9f6bfaf8ab36dfe0f6db3ee3e3ee5fb717e3793e7f8db3ee3e2350b08e46a16531ec6ba2649956859feb741f3e1f6bf17e5bd7c9f3feaf5d)) (k 4 10 0x5f9565396eff0b343c4c5397c7d166d7156a5)) (br 21 (k 8 15 0x9f4ac1c6d66b16e4c94a4fb6c5996e7fc2c933ec5ba5eab16e919b6539f65588735d668b1b6859264bd567d91321ca535c9abfd1636cfb2acb3bd9611732541d2f27a8eaaa92def33c929a24cab5351eb088f928a651c4fd7cffb58ab2cc935ba5e83edc47b7623e4ab097344d1fb5a0e97d2c5f91d0e65fb5cb95985face262f448a625cacd5345d56037a84ab39afc23ce69f2dcb36d8db2ccd150df76f10e2ad4a7f9af3f) (br 57 (br 183 (k 7 14 0x1198bad248e7a1aceea98875cacc5e9fe8593ea9a2eab1664c94a5583bbfd3e5bb6c6d9a2fb1532e566559f66d9b41ac7b2ad0b599f6264a52acb76d8f46d9729894a6ba2e839fe2fca7898b33fe16419f655) (br 171 (k 5 10 0x23d2f89a0eb348cff1670b17e4f85f8d689a6f1d445fedb14efb) (k 8 15 0x59254d14d455af45b8fb5f94e27d5635cb95984c36d6e628e22fca72cc8f97e4faac27c90b76da46599f6858bd27d57b717e5994e55d2c599566d1665511ea1a0e979256254d5849aa176b41d2f2169ad173e25eab23e97acc599263ed4e6b97e559192350bb58a9a4685acc932ac52a1689b6d6e48e5e83e7f022c28f6ec7fdad4341d2f26a9ef244698aa1a169aec462a8685a6b455a48591a5f91e1671f3fd6e1b68593f5f2acbf3fed6a19a148e5e83e076e11ec52356b1b64fa46859feb741eba1f))) (k 5 9 0x12317e8fc4c21d7e5396eff0abbfd7e539665f16e6d9f45396ea5047afcbd2de167d966d7)))))))))
(br 57
(br 183
(br 109 (k 7 13 0x4d4b742ca5052cd52d8fa264d6228c97b2267fd5d6b4452f8eb141425cc7d1747850abcab898509564ec4c8f93a8ea2257bfd235f93d7d90b3ec8fc4caf59b5416eafadb1f42d3d45e9ab588d18d19314b7889134d517abc14155192dd0b599f6bd) (br 125 (k 4 7 0xc5aeb1d5352485a3e91a32d1232b3) (br 97 (k 5 14 0x395c44547469154479a9675b5434696f1f48d0711f35e6b17) (k 7 15 0x59cbd45c7731c4c6d69da964d46b26b6b4ec9dc64c589855e6b3b52d5f8ba0eb30abcee26838b32362e8317b53cf64c51d465179da97232cea7a268389910e5e9924ca3d5f2dc68a32b0a7c8e9ae6f59c2c6ba0e5b98e22e85c750718aaf216d759862a16b389a2c8f8c72f48f97eb315f178989f2ce16ab))))
(br 165
(k 8 15 0x3fd13156415b14eabecc92596a8a711862fdb64be6aafa34a6956b0a5e83b14599570b24a82a3a6a94f3fd2f9aabe27d2f47e864bd0750cc630cbf28cdb3ed1348d1a2268f5ad434bd07628b385e1c55855af4d52847d254e212a5297a6eb0b133fd239a8fb41d234688b9b75f51d3741c4f9b74f3fe162acfb2cd8aaf0b336d8a8b917af88bd7c9f3fe862771754cff9a8af45cfb28cdb2beb385d5c3fd239a8bd3891f2cc8fbec55c4d23628ff4de16c7)
(br 174
(br 99
(k 5 12 0xc9244992846d2547d4951d171255893a8d282932c504c9671d1b47d6296e85b54bd)
(br 87
(k 5 11 0x1b65ea34236264748d8ba4a91cd46aa9e378b29a9feb0c2c5ec644f9b6b70fb4a966a49a2c5)
(br 171 (k 5 7 0x12b36c859b69f18a5ba3235e6abf3466ea6b5f1b6ff) (br 51 (k 6 14 0x11a6a96a62ae45e95626e5e9ab1f51db636e568ba171d26e44543af91e50d618fa9f1335cc304392245afcbd55946618ab2f50b28db6ff) (br 207 (br 3 (k 6 11 0x13557e9ab0a344742c2acf6236d6c513e59add071865f93e28db65589f36d6e858bd8c88fa474d4956141d8a1f) (br 15 (br 98 (k 4 7 0x23e85a474d1f72524a8cd8507) (br 140 (k 3 4 0x1bb1158507) (k 6 15 0x14d5850706ab6cbd35e3ea3a468393e7fadd5f2eed091fa6a4614db9aaa6bc7d5f27d233fd6f353ec6ba26af9ff0b))) (k 5 11 0x37488ac24d589a6abe3da345191c6bc2c7fabe47cff298f6c50db8fa26859feb729f07))) (k 5 8 0xb727630e5627ca36da6e7dc7c8fa6eafafc91a1683a3e9ba8eff))))))
(br 219
(br 192 (k 7 15 0x42cd745ca741cfb1115862683a467da62274b55c9aebf20e7d8aba6f1345d073ed7fbf2aea19355dcdd55d43586264f9137d89f85d7c55505515694f56189a467da0f2f2da50d6d9aa0a928a2a770535531494d7a69252a311535432872b8e86bd354341dbb1f18695a8697aae44d2f55e0a98a0e287355a55920a6ed353126b4588a16918db2873529aa1cae3aff) (br 99 (k 6 14 0x3454a3aa0a6ac756d25e7d25edd1458e9253e9bad8f545563ab6a9a3e8dd476a3bd2f47fa5e5f97a3fd565993e5c919476d26d23a5e92f3fed23d) (k 8 15 0x1af20eff1f683cbcafa871f11727c89bed0baf92b48dfe13e5f946db17e89946fb35c89a226bace3e36d1741e5e6712b30e6a8c8d18ea4a5253545d2b1e92b42cfb30caa4c5255a8a9a6b5f51d074dd172daa9c7d2fa28dd49505257624dd1f57e5b9f1f63eca30be3e1aed11dd614f91d1aaaaa92b0a0f1335d7e2172b36c85d4ca1cd5fe45d07978dc44d5f3ecd75f93e126519f6bf1b69fcf8dd45d35979ff57)))
(br 228
(br 192 (br 90 (k 5 12 0x8ecd48fdb5695849aaa7554151126a5ba873d4953126aaaa6349) (br 186 (k 5 15 0x26a98a924cb756d1f4a5355554f5054948294b1d15f899f692a468b92541616bd) (k 8 14 0x14f4bd1f262ff47497a9e7fd5c42c71234c5d7a5ea79feaf11fa9a56a4a2e6717e2f4a1a789ecdd4717b4f4bcff5794f474ff17b2f47c3f7b26aa492a5eb1ca99aa7fa3a4747d314d5374bd338dd53c8ebfd2fab86297f372e4d5256ff578dd354bd26e5c9aa7fabc7fa5e8f87ef64f4c514a68a6b1d3747d2f58e26a46b5505374952f4c523a4a8fb25ea954a6a4a41525b5a5e8394d4948ecbd6b42d0750f0e42c6288e8594c7b4bd0750c6e54cb93feae18b3723aff17e83b54b9578d5294bd125a68fa6eb1482a267fc2d8e6d))) (k 7 15 0x475054948ea4b690bd5b4dd9aa9288a629289ad65315c63bbd2f2b8925476aa98a92414dd476d24d5315277a6d1595563aa484a8cf139a9694460a4d64ab5232b0a62a4ec42f4dd9aa928caaa98a4a8e8aab74d51f5252329ac74bd3386ecd55526a8caab0549485c746e4754955519315054948ecd4dd5855e1bb3555549465311f52520a6ac74bd63dd4b09b62acff9a96144e5642d1947ea64d6932d))
(br 237
(br 192
(br 99 (br 162 (k 3 6 0x68c756d4f47d29add) (br 186 (k 5 15 0x226a4a3298b756d2955526aaaa33053547d4f525474bd) (k 5 9 0xd123d4b1d14b3d24a8e9f44f51d55543deb74bd0d52f4a59aa321f4dd629133fe166d))) (br 171 (k 5 8 0x13754c61bfc7dabea7a5e7fa74d18ff9a8ff6edd459a164adf64953d4d5b650d866d) (br 87 (k 5 9 0x41d2342c9317edb1f66dcdc689b65eaac4698a82ae44f9b6ff) (br 27 (br 207 (k 6 13 0xaaa7b756256b4952f22f0711d565314f6222dd0ba6a4a97a0fd51f65f8be37a9eafa5e7f8f441cff42eee3796d8f92f5366a6ed14af9fe858b32fca644cf697a0e6d) (k 7 15 0x1aa8d1ab1d4f47d37423affbbb4e27cbfafa8ea7a5e475494f525b4a7446a3a9e8fa6e8a9a2e9ac44d550d2541d2f306c587d3bd525ea3a9e47525b4ef44953ab6a7a1d4a58e8fa34535525176e94f4bd7a3747d3cdd42fdb64a97a8b9663d)) (k 7 14 0xfb42c9e8f642d4636d6f116249a91f6adac35d2b8fa468bd349aa572529a91cbd0713552566a98ab30cb344cbf4f6564acee4be2e3ec93172b34f895922b335c934a888a334555452cd4a6c15251664ad7f1d4f5b62ccdd35d7a67)))))
(br 171 (k 5 7 0x4c525292b526e7fcb44dcff2c949bb9ba3fe6b51) (br 99 (k 6 15 0x8ca62aab74a69752514a62c74baa3a929f4bd23ab69556e8dd3e97bbd23a3e97a3d11d9aa8685a326d2aa92a62a4ec48e97a474bd1e91d464db691aa2650511ea58eada474fa5356b4bdbb45) (k 7 15 0x2347d13e59b751d2f4a6a4a97a0fd512f2f8b75f93e7fa743d6c4a395fa6a4a83a5f2d544a888e92b12eaabe9a8ab2cd8a8ca16495353151942f6215659b151942eea6d1a244e564a97a8b855afc8f23e6b3ec8fa2f2b44db625685c742de3e9791eb92bea1c4d666b8db6199c559fe292d54dcff218a6a92d53fc5a31525354b23552d2e4ff9a9baaf))))
(br 192
(br 99
(k 7 15 0x628d152c746aa3a52cf492a3a7d27a8eaaab08952ab74bd11942d4a3ea3a6a8ff4c5131f58a5acaad0dba5e9b43766a4a94aaa94d37519829aa3ea4a4967a355052963a5e89ab75052953d3547d4951d3cdd44d58a315052963ab6a7a474fa23b4d585bb45)
(br 171
(k 7 14 0x4dcd52e46a9664a9babf27c44db64fa574f2a6a4a6a8bcbc8ebfc6d8fb5f9254d6be4ae9e525174d65e7fa744153a9e9055ea3a3edba23b2b3ecb0a930b27a79ccdd495a16495f6b51533fdba9a93db0913474ff4e8bf53c8bcbcffde8b33ed0b5aa2c4ec938ba467fa2644db648d257da166d)
(br 87
(k 7 13 0x85a8e8ba0faf1565ccbc959b74f1b6ff0c5555259b89f36dfe27cbd6a8c55c9546e85341d439b8a1cd5fe29cc56a9726d08cb74c59b91e2f5aa7fac25cdd492855c4cc34952342e6a2e561958a1cf5058ba92b516a4c94a27cdb46862ddd613e8fb41dbb45)
(br 51 (k 7 13 0xab5f9872b0b21bb1f51d2f9aaa63554d314dda4acc95a5444d0b48e6a8c90782895d0d4d8ea4a9eb4457d668593e4990b5ed466b9871713a4aca59a88fa168bd360a92868a747d18a8d414d52963a9eb6c599aebd) (br 27 (br 207 (k 7 15 0x37555414a5494d54f47d47485af43551a294d58ea7a3e94d41dbb4523a9e9076e92f3e94d5852f4697bd513e42d4668523b5a5e838b336c9f5b8ff13e7b05c3f1b6b74bd0716e0ba5e83e1d169d0b78f8de2dd7eafa5e7f8f47fabe858b31c44742ca627cf697a0e6d) (k 7 13 0x1aa8d4f468c74a6a0edd1f442ed6a18bd97a0e5ba743fd6e2f65e83a2c8e8fa41dba1feb750c8bcbd074ef54838db2cd6ea1a17bd1b6c5ad644d17559437d86f3fe161feb75ad1f4bd0745dd468895958b728db68b92f5e91f598aca9a92a63b91aa929bb516147fc77aa3d2d630e5ea1a0e6d)) (br 195 (k 7 15 0x315172168b9aa8d4f47d49468c74a6ac283b7461946559f659a16b50639a98aa196e85ef42ace23fcc65b95f3fe166288c9c4b718d0b31517752569d93e2ddb67da16599546aa0e47aa65ad2f41dfe4f5726d22e959fe9191f899261feb755861cecab519437d883a7c5f3fd5f8592b18d5f42c85addb61f) (br 131 (k 2 2 0x45d2b) (br 151 (k 3 4 0x4754d3ed23) (br 91 (k 4 15 0x5566a68a92a99af1f59d472f55f27d2342cff) (k 6 9 0x1fea721c59a7cbf186899f635e168f151b9abe9aa3223eb391a176b2d66d8e22396b585258c8db46a16a3))))))))))
(br 99
(br 162 (k 5 10 0x10b45d25354b897268932828b923cd152c756d24a8e9f4a6ad6b0a5edd) (k 7 15 0x26b1d3754d2f44d5ba2694aaaa0a6a8fa9287d3563a475055edd4555316e9aa26a4a354a53163a374fa5e8bdd891d5b47d2f733bd1aa829ba3563a5e90b315194d7aa374bd47431a868ca1787de931474b9d8935355054947d474bdcc905374bd476d26d23a6ea9a5e8dd2f51d534da4947d2f51d537622f4b8c777a3d))
(br 171 (k 7 15 0x125474aaa9242e6b9915553746bb9ba3fe6a6d13597a9e7f8a6e8d774d4dd368f46ba268e9fe585491888ee8d773753536954a4a624ae3aaaad4b0a6e24ca33ed7e2fcbe5847dafd1e42d3e15e1f8be4793e6dcf935a79494d65e7fef48ea6a555255853552732474dd5554d1baa6c15352929a8c47a535254d498a92312a91d415773753536ec4aaa625351dd196a53cffbb9bab0da4b0a6ea99ff2d) (br 87 (k 6 13 0x5c5671fe83a8eb3a9f2b1ab17524959b68ba924318a929aa5344d4768a592ea9688d5c9fe42d1753446c768b3522692a4683a328bd8451a0e61966919f6dd) (br 207 (k 8 15 0xc523b191ff0b2a6b09729b93557dff2d2168c98a5b51942d5f96f548e96e85a325b497dc48748e5a9d25e7f8f44ad496291a8ca166d12b47d239a92562a16526324dd4753d5f9699c5666ab691a2cc9f5b92f8ca164d50b23b1926ea3a9f2d33ef45c55f59eaab694f536c2a4ec4525615666a45ebe2fe323fe1623ec2b6d53216accd54923ea7cac8fc5cce36d1727c951bab326a8f995b09076ea2c2e868db57d468fa6ea3a414dd968c40f451116ea3a2dd7a1aebf27cff4e9115352541d2f9691d49497cd4714650b3689ad4d49226db4ad1723a525ba5e895cd5a347d61292dd4e9613765a2acc35aa2ccf51) (br 27 (br 195 (k 5 10 0x14353c9f6fdaf41c8b9f683afc5ea2f2f18a30f664bebea1c7c44cfb6d94795aa6ff) (br 30 (k 4 5 0x1175246d9672d6f46da568b96799) (br 150 (k 3 6 0x47daf53d4757d2f) (k 7 15 0x35427d8a82a349aaeb1d1f495a2edd1aebd11a4d5758e8fa4adba5ef548f9777fb5e2f65ea392ba7ef444ca52e4d130e6a8c94f5554d8e9354ae4a3fc8bcbd471f74fde87db6d5328ea7cad4945e8a4176236d535252b45c3febe97a8ea793e8ba888fcad17526d29d)))) (k 7 13 0x83d3dbf2175f20e91a2f2f12ba28db62d1759cfb4ad7248ec31f1b653e56a9bfc3fd1f54da25e84bd1f89accc348d0b9a84b56668c4e921f6bf2cd1f9585ca628ec7d473fd0b1fefb135525aa88ac31311d3fe3f2b6d8a1cbc9f47e2e67)))))))))))))
(br 48
(br 165
(br 105 (k 7 15 0x57c9f1ae83a26ff24a4a97a3fdaa8291d4c4b9d891d2f47f93ed5414a7a3e7f856518f7022a8b94165a3fd6b9f26a8ea0a314ad4586da3c6f3fc9f22c3feaeb5a0f9f368c329c7a2a91d2e65a1bc8f3fc9f5adbc6a8bd314ad09af60b9abe04da1e97b2a85e84d5728c7fade51e056a2e447c0e7fad445d495a8ff1edbc7f95733871aa8297ac7) (br 81 (k 6 12 0x1174948b8889562692a4623cd4aca0a6497a7117a689239aa34195834787b1787dabc871f87dabc4bc78de4fa9e7f97f0b) (br 99 (k 5 7 0x5e9232ccab3526a711b691a26599f6c523a2fcbd899ff0b) (br 45 (k 5 7 0x11a31cd46bb1455c2d6f1353896b1ed078591a2cd8aaf) (k 7 15 0x3142366a628ab85e1c6288e318e2afa6a469876f21757018db655a5f171aa82c448d4968630b1348e6a0d282b6c92b44a7cd517526162cd8aaf18a29cb330ede2b18a2350bc390bab8db1b68ba930b154711fe5c9ab3523485a46899f659b155e43)))))
(br 183
(br 105 (k 5 13 0x35c1f62618f135c9866b85bae4c38fa0e8f10e618fd3f14e569bc9f17228e266ba0eff) (br 99 (k 6 13 0x7da2eaf27a4492a6e95b131a47d1b67d8f655946a518a318f6419f659ae489a46859f6ff1324a8fa52b0c8596ebd) (br 81 (k 6 13 0x11341d252267fa46226a2cec7b36caa23cd43fc8735e6a711b62f49f36d239aa342acd5578fa3557252a267f97f0b17a599b6b724a4aa0a11a52cd4956a9bb19) (br 45 (k 5 11 0x7d97edb20c4491e4caccc32ac36cdd579ae5f96e53956599868b) (br 51 (k 4 7 0xb32acd12541eef644a46db27c528fa6b9868b) (br 27 (k 3 7 0x5fa467d93edb2ccc3) (k 7 15 0x265aa7d8fb47972b322619923318bd59b6c4f9ba5eaac2acff48e6a4696ec30479aeaf2acb72fe16918772fdb62f5f62bc6921cd72ad6614b352dd868b05b94c636d9873456655935234b7618db48d1329cfb10eab156b330d161f0fa6b8a727c6f529862b)))))))
(br 201
(br 174 (br 99 (k 4 8 0x23a899ff0b4d45e972b712a4cb1519) (br 69 (k 5 7 0x21c7d35cc31ba2cac25151d3fe6aaf135579fe6bcfc8c9bab0a6b57) (br 45 (k 5 10 0x42d191af3f1fe2ccbd3fc864648d168b242cff48e6a466c22cdbaaf) (k 7 15 0x42d193746bcfc858db5ba3262ac2167134ad0b3fd239a8c9444b22cdbaaf04c85a3220a2d28a7fa3b35164dd578dc7f8d79f8ac5f9fe2feae18ab345c8d27c235aa56b6cbd5790c36d6e85a323146897a430c64696e8c8b44697b352336116459b755e67)))) (br 69 (k 5 8 0xd252cd48d2266bb1519125416165b98a8cdd43ea3a569bb45) (br 99 (k 4 7 0x314d51f462c74ad15e349863eb74bd) (br 51 (k 4 6 0x6dc74ad2f4dd15a345358e9ba3fd7aa3) (k 8 15 0x2dd1942c529fe6b9733f2339f26ab09ba42d6b57171a2a62a488eb55453fcb99a85a9131d2f4b2466c2254bd2cdbaaf04c5c8bf27cff1ff57de9354650ba291d374bd67eea1fe5ccd4171648cd84dd578dc7f8ff1e89fcf8dd0ca3d5d67e5a8ac5f9fe194a72f4ffc3b3e53d2f2fcffab8891aa35972b327c5295adb2f55e431fea28b74650bc390b0f73e2e67e2e46897aa490ca6a8aa48b4a2a4a5917285a467fcd48cd8459b755e5b)))))
(br 219
(br 174 (k 7 14 0xb93fcd71fe5b8f647a0f9f10e7f9aea31fe3fcbf518ff27c3f5726a8ca163fc9f698dc5f8dd2f46e27c4793f9f1ff576990c439ae6191f17a4abfc4dc877fa7da6671fe5f8ff23e6babe4f9ff9f698ff35e7e5b0fa439ae3751d2f5868b1fe61972c7) (br 69 (k 5 9 0x2947d35cc326a83a164650bc88d730cff2925d1feaab1ef6294ff35d3f4525e4bd8e3feafbd) (k 8 15 0x36d2322485ad44fd147f9ae3fe8b3f1fe354b92a89fa28dc7f97e42d6b5725e5f9237f8ff2e4c3368a51f6ff2e43e97ac32a87fdec32a564727e8ac707b4acff2f6f64f51d2e8ff919122ccc31ba6a97aa32a85f9ff7b48c5d22459906618d52173549546551287f9663fd8f7b12b9112aa49747fa7e8a2dcfb42d6a671fe5ea8acfa7e2dd6a5b1232b4897f9254753d414da35495314ad2f4aa1ab1d495054f56ad3)))
(br 228
(br 174 (k 7 14 0x1192168cd5caf93e41dfe57c9f1b6ffabb4c5c9fe6bcfc4966a2396e85a3223c3f5846f47d4f1b6a497a5b9a2ff1fe9f6999c8c88f57c9f3fda63fcd79f96c439fe6b8dd2551d2f586584d53feae9fa2c6e8431aa8291c591bd618588e98e6a5b8dd415354751a8c8fb62abc2658a3e9133fdaa3255a1f5316e97ac7) (k 8 15 0xdd18a32cdc6dbfcd52e48e8fa2cd5a6e97ac70db7f8ca479aa5c8ad1f4dd2f58e431fe6a9722b47d374c32f58e6720a255ba4d5aa5e8bd42d43466d2a315a5eb4c315053766a2b52a2b48a495315ea93751fe2e67ec3891bfcd52e55e1665eabc861952b2f4ce374ad2f58e2b4bd698ff47c56a3a5ea8c44a46a796c474ba44a9e6724644a9e82abc7f97a2ccbd5791f6985e966af0fdec555056e8fa5697ac7de8f4b5a5e8388f41f0eaba7e23262cdc8298aff3555e5c92f41d3f09f7f9aa5cabcb64647129a569bac5639254753d415a66d16ea1af61666195735172b0cac9ea63175255e30cb326a3891a5e9498596ea3338b71239a93d95a2ea4abcb649495c75054f45c9ff8713e7fd5da6b5))
(br 237
(br 105 (k 6 10 0x44cff10e619ff4d28e9ec452541c2acd78fa9e2f489b6dfe0be43bfd3e671727f9af3f18a3e9aa5697ac7) (k 8 15 0x2931942c7f8f48c96e85d14a48591cb5e3d8dd329fe5e99c8c86dadd0b464cf5d10b466bb57155328bd558b336d1e2549f2f5aa13f1d48dfe5c87fc2cb92dd193142b5b6315666897a430c65b91a8c8b4889648c9bc6a9567fcd4ddaeabc629ba5697a42d191bac5368dd1f4ad2f46d90659956619b44a4f4c514b1d1f4ad12add2f4aa294950fa4a97ed515ac54946ec14bd26a4a88aa49e6ea1f4ad3768a0fac4c2d352dc559f6c5466bac7))
(br 174
(br 99 (k 5 9 0xbaa1264951f43e8898e9fed50fadd15664ab4bd) (k 7 15 0x1192168cd5c47abe4f89f2dd3b7f95f27ca99b6ffabb4c34d727f9af3f26a35d1a2acdb5ba168c91f17b4f08f21c8d559464c97a4abfc23c877fa7da66711e5ba0e3fe7e2fcff1195c9fe6bcfc8581d465b10e7f9ae37495474bd6186f164dd4d561354ffab8d79fa2cb08d52b48ea8a3918c1c8b4591fe6f586164fd2317a4f96a8e98e6a4d42845a6ea3b051a51a284b95b8c98c8b33ed8aaf))
(br 99 (k 5 8 0xc53547d1ab3d08f5298b1d24aad0952655e34895265863eb745692abd) (br 69 (k 7 11 0x11f1baab23d6154c82bfc5eb541bc593751f9b92f558dd7f91d6a9b46a931475fe4dd2f54cd53feae4dcd53fc9ed855e5253533ef4a9aaa839614d47f9af3f1ae6199ef6344592572255507a79492e93f45) (br 105 (k 4 5 0x44cc335c6a95a82ae4828db2f63aff) (br 51 (k 6 11 0x3fcd52e46892a5993ea7d149b8db7f9aa5cef45692a3e9ba5e8dd2ae7f751a24a9665e8b991a9e448f45995661ad42ccdb9a87d2ca924d5194a9ba3fd7aa3) (br 45 (k 6 11 0x5fc650b0f4468d52e6325b8db85e1d7b1ff3f22e6d9664fa9e42cfb2acc32cd6a1672b45d49de85baf45cab44a9f45b98addba8ff4bc7fc8c472254f12a59ad47a354ff2e4daaf) (br 33 (k 5 10 0x464164723294e5e8db7fe1c4bd666897a6dd5d7b10643912314b9355664f8a56d97aaf) (k 8 15 0x39194a73fcbd156529726b9ff3f16e858d79fe7c829ba5e92f2fcffde90b5ad5c479aa559727f91d1aa52cf4bd2c8b72f4c5378a2c5d2f4acff44c7fc8e6a355555354531525466c2254bd2cdbaaf0a52f5b67d8bd558a761862a3c1ab54b95987c1326aa492a5e91917255e1faa2e6d22e47a3fc2e4ab9aa32a1a1799de8a7cd50b67e8a3144fb544fbfc5eaacb9166a793f45578dc8c87a2e4d73fc7f8f5759f96a2b))))))))))))))
(br 30
(br 183
(br 174 (k 7 14 0x172b330cab0c65bb6c4698a491667d9566d9e4254639a89298e862c29aabc6f2fcff858bd3fd6e35e32a31b65990b173191b6b71a26ba35465b17a4692a6d93515e8990e7fc2d191feb75199c42d178e97b53c8989a622ddfe5c986c71566da765393b2aeb0a23131af0b41d1e2271f1f8b935e7e11ab9474c335cde2ad3b2ddfed3) (br 105 (k 6 8 0x89a3c6f31cff20e479495363e7fa745e9a28b91d4163e7fad46194e47492639050bdedb1d4629d4931cdb2d) (k 7 15 0xb32acfb246db2932d1544d56661956b517a68a2e1fe918bf0e88f3520a7142c8d4ead242d432933596a8c68a2e2467fcd4829c50b2353ab490b50d35968ac559b65265a2473542c8d1259aa8685ad569167526869aa4685cb5465b0ab62a86858ab1587fc2d35518aa44c7fc2d433153ac7)))
(br 192
(br 174 (br 99 (k 5 10 0x3fd1d23e89972619ff7b1865c9748ca167dc8c5ea3a890fb33a6f4f) (br 105 (k 5 12 0x2249baaa919131f57c35525585078f907a7abe36dff9f29e2f5fe6712ba7abe7fd5c6b9ff3f) (br 51 (k 4 6 0xb930cff2f459a2e3ed2a5e88948db6af) (k 7 15 0x47cff11a85e7c5f9ff5723a5c8fb6b9ff3f16e23a462569e4493d234c519462aac62bfcd52e4da3fcd52e49242d19234b7518599194a9b68bdec559aa6dd3d23224f2af11e5fa3e7f891264bd45c56b6c5a912b31b6a35790c44a9e35cb93fe7e42d19234c52dd5e5b)))) (k 7 14 0x7fcd50b234a79fed31fe3fcbf51d5c53966225478722644cff4dc8e4f4ba1c512a7a46c716c38a166290735c6191c85d3c8948d5e0985d11d4f48c5611d4f225232188911d4f48cb61ff5761cc7699b485917112d126a95578c3216a3ab85981da6b5))
(br 201
(br 99 (k 5 9 0x42cc52a7352929aa74475133fe1647561495315258a53523445495ba335d) (br 174 (k 7 15 0x3fc6b9ff3f17a61a2e4a96652d35585b6234b9248d145cb336d464ad172ac56b6c5c912b33cabc5f9fe36c6dc8c8953d5e3717e7f91e2b12b45cb336c599b6a35790c7f91e345494ac5baf51715adb2cd5e5b27e7f97e3452b45c44accbd177bd91291b6d5e67) (k 6 11 0x8ea62a4a4a9a91db48fb2e468a2ea4da4da172b3254d12a8634acdb2ce5aaf2929aa5a4d50b1672d518b0a6e7fabed357)))
(br 219
(br 99
(k 6 10 0x4bcff225232f644a472d18a85da42e8b95fabe4ad1f2ddfe988ff4c74e47da71bd5f2fc8e2dd123fe475d)
(br 174 (br 51 (k 4 7 0xff2fcaf87eb08de8f8d1524bd36dfed3) (br 45 (k 4 8 0x47c892fc4757d230ff5a8ff91cfd7b) (br 33 (k 4 8 0x83c7d5f3fc7fad47f9b47911335e3e5f9fea3) (br 27 (k 4 6 0x23e3551d519743fd468923e5f9ff23) (br 171 (k 3 4 0x4fcd3d7cff17ea3) (br 81 (k 4 7 0x6f35cbf21cff10e6b9ff3f1fe07) (k 6 15 0xff1fe8948c6bad49184796e83c7c8735d3f57cff0f85ba0e7f87d6a23c7b41cdb9f246449e47f9ae9196a07))))))) (k 5 8 0x6651eb5a0e1f1ff5717e7f8bfab87fd5d6ab4a8c5b)))
(br 174 (br 99 (k 6 10 0x11d2bcb930cff23e899726188eddd5f51dff7b23a89972619743163a5ca6244561899fe7dd3c5e9a6890bf3d9b6859f723) (br 105 (k 6 13 0x1af1f20f4f57cff23e7fad4b5a0e6d23e7fa8c44cd78f91fafa9e2f4db7f99c7f8b5afa9e070b729e3e37abe7f8dca7a2eaf8db7fd5c5c8d54de3a6b9ff3f) (k 7 15 0x8f172bf3fc5f9ff570d52ae3a5c8fb6b9ff3f16a3fcab85a6a8c91a6296e2e48d464c524848a46631b6474648d2dd464d456b45172acdb26e6a97291912b33cabc4797e8f9fe244992f51717adb1aab3166469b6a35790c7f8d15244acac5baf51736c8ca6a62acd5e3fc0e166b51ff232267e5b10e6b9867f97a2cd171667da54bd0d5bd91291b6d5e67))) (br 99 (k 6 10 0x13517b2526b054f450d2fbda9e44a46af2c2a495498a9e44a4648f0e42d13476f72d23a41616a1a7b69) (br 105 (k 5 8 0x5ad071aea32be7fcb492b12b5ac283e64cce1c36e9eaf9ff57) (br 45 (k 6 15 0x4a868bfcb935537368b92350722e5e9a2b511c8953d23cc8713148de48b92348911d4f48f62234c5b48952f4d12a86d91d4f48e5aaf) (k 6 11 0x899ff3523f4342c8d5a4a19239a8c685cb4b52163fe864d4b342e5b571664a9a2b486dbfc88b54b91498591a62da4da45d352f4d12a89da3b7b2254f48e5aaf)))))))))
(k 8 13 0xd725e83b1492d7c91cd45f96655c2c83a5e8d30c439ae36d1a3fe6a2fc571bc8785a8c48d259a935526862268f4ed4f3fc6f2fe162473515659c2c55966c545dbc24b352aa8aae8db46a161fe92cd52342ede5b0ff5194f27d1eb5a0e16a23a3d4f48c6f27c89a0effb78b327c4f9e48b0de7f93f8113e2f49f255464889f3fd1154d177513e3456a2a86f3fd0745d142349529291189172d03b4c88a6aa487fc2cc5ba9350691d41511a29615265a374ad2f46d9867d9669d2a94d34f111872514c47e4a88e4c8f9fe4fa476b23e7f93e7dd0d2f3690b166d31a638aa23fe6a3fe1655519134c43ebfc1a69d8e95ab923a6e97ac307b7f9865c9547f97261a8c9215a50966d31178e8fa529f689b147fc2d16c7))))))))
(br 159
(br 156 (k 6 13 0xfb41c9ac2c92aba3b98e369a29a905acae451a46a99aa4d46d2ccd15c8d52ad5f3b27a969ba92cc45ca3e275f659a465d892bee6ed70d17d92d345b669a0e4150750e5685a46ff) (br 93 (k 4 5 0x651f6ab1f648d4e6bbfc4a9b659a4ab9) (br 165 (k 6 13 0x11f0db4d50b34dff112ba9a856a5668a0e88a9b5d25691e1c9adaee31d1556163b491078e869dd4c5556228fa4b31) (br 75 (k 7 14 0x2acb923a7d972c71b6ff1fe91a0e41e16246fb41cb36ddbc7f9ae578c55c91f48d071f70bb7f246d8b9515533fcde3ff4650d5348cd3c690bbb923b09ba9aa3fb713a42cb35c92342cdb4d5fe42d5793) (br 48 (k 6 11 0x8e9ae52cdcab13e5ea566dbfc3163a2560a52ae4559fe5c8b969f6c42cd336dfe5590529573c915648cb3578b348d163fda7b710b3ed2b9b8d336dfe3fca5559052957393) (k 7 15 0x4c4ff1b659956af1f64ee16a31b682a7ad3286a9a5e576167fa769588ca4a3fd0c932cd537d846a0e9da16b921cd73fda63fd3b919231726b9fed3246afed87d966af0fb36e867f2167da8c6b9fed348f9236c9348c91a2c4191659a46af2766b9fed3db93c6d8db519232d905338d73fda62ba9dc2c85c7d2f3fc7fcac92a3e8cbec9dc8c9f93))))))
(br 162
(br 150
(br 93 (k 5 9 0x2168ca3a928ef2b18a92a0a6ea7c62a3a5f95a82b6c56972b3) (br 165 (k 6 14 0x20a5c66b13179a687ddc55382c7c519866da162cf71b5b22a7c740bf4f5f68393261dc5b6a990768a6a36c7dd4e631122268a5725) (br 183 (br 48 (k 5 10 0xa9cd5434ecfb42cdb2cc68a929ad5c42e6a7d9a2415b6af) (k 7 15 0xd11dcb327cdb1b6a991da4b4c689b6af13562a3a829bac70dd4d4a7c456189864c4d1197919525f634cfb8fa0e20aa4bed352d61692a5c9a8b0aaf134bc4aa0a6e9cd8e47d2542cff41da6190ee6d966458d11ff3536d5e3447fcd553525a64dcb0c4d2f638ac3eda2a4a6a52461b6c89a3ed169889a173536d5e26b134952f3fd0b3ed8e4f)) (br 48 (k 6 11 0xdb2f2b0b45494d4414994452a59a92415a242e6aaf0b3222d14d49aa5f494be945993e6d889a0e9d9f6d12cc9f36d2ea3) (k 7 15 0x1f6d136cb32e2a991368a929ad5c7d9b64d553898db97882bed2585b1c7d91395a9242e6a6dabc8295a62af292b4cb3aa6599166d889b14954949a9a305256b518a9296a7f18641e9e92a5da636f0e1670536c5369e61a4a97bd9355244671b2b42d5e30ab0aeedb30b2b23288aee6eac2d1525352c29a8db254d152577584dd4d52e19ab9534ad494d44a8d1829b630d254bb4c959b64be929aabc9f93)))))
(br 164 (k 4 5 0xbe9654cb54634a256cd4dd) (br 104 (k 4 8 0x14a9a8a5236224cb153d23e8ca6add14b25) (br 154 (k 7 15 0x256b55e482af2ac995850d4c535442d114ea324ad6a1a98a6ad745e59d50d114653a97df48c9425adb462a0b4d117465114bd1f44d8a6199d1960a5aa34528de5794e45c9f2cd6aad2567f88d8ca3edd) (k 6 11 0x172d5234dd444928c5356b23572ab28dd4669a0d354e272b226479666bc2d198290588d74232d5a6afa5aa4a9ea226e895a33055f56553482c46ba59)))))
(br 165
(br 150
(br 154 (k 6 12 0x5a98669c4495c153b0d1bc8d1b88952ccc72f25cb46221a49d294c72e55317a63972ff9cc4d2f0aeaeab5a5f715463b2316aae82f6e2a8c75134eda30b) (br 164 (k 6 9 0x17141d0b131b8b43234bc5296a62a4697df4619434bd8a2de9b957b55556a344a75f5c5614c542d4b1d) (br 149 (k 6 13 0xa186d468992d58aff4c54f34c3fe9a98aa6a3c7d0729e7fc8c7f905a9a47130bb5c8c559468a9ea54158e2d4c353dfe9bc7525) (br 109 (k 5 8 0x2233130c2b4c58f97e85bfd3b18a574bf45a9e41511689871d) (br 104 (k 6 10 0x10b30d4f4bd23172a7c7cb89514e6a6174a5315719da471316d4f53989a9f110c2acac555505296e25b48fa4689dc6ce2e57d576a31d) (k 7 15 0x444c9147ae9f62735389a5e839312bb1385898c2d2f47d079289d919058eaf448d13d6a3a3151d416ba44f0a47485a4689ab4fb5e8752555531417e7525565414c5aea2c6f18a9922698becc3b888fcc47dbfc62c4ea6c7))))))
(br 164 (k 4 11 0x234a53557d8ba4610a16b6cd53d) (br 154 (k 6 11 0x6d9761a25ebfd5389cad2342cac8cfb78699bac51bad7a785bd3a5caa313356ce3568695c5c8b93b5660a95a4725) (br 104 (k 4 5 0x226dd3142daa52a695af6b325) (br 94 (k 5 10 0x8b9ff43186b303ec5e4aaaa7a7fa9ad72ca7fa9aad22edd) (br 224 (k 4 7 0x117c2a5e27b8592c1482d6511) (k 6 15 0x45d2b36d6d2347120b0b06394646b3aa6a57053753d8ba6234e4a8fe146160a629baa694d3154352a2259)))))))
(br 168
(br 156 (br 105 (k 5 9 0x1a26baf4ad15935e6ac54f4619723aa6b2535453ccf898d785a0e619ff05) (br 99 (k 5 10 0x565356e95d4d60a5ec4c82a4a5297ac3099284fb6ea0a5f9a2ff2e46a8dd5557b31) (br 93 (k 6 11 0x30ca517a95905aea93372ca9ad845ea9295a6a6515e98986ab08d5794ad512530db64f966b920a9697aff) (k 8 15 0x4ac859b6bd34485cd49ad249a913294ff4ecc342cdb5ea922f499688bd34535526aea32326d9a24962e4bd239aa922931342d19444b0caca6c5ec6105aeaf52524b1734492cd52bd58bd27cd136c9da471728f675246d9a248d3b9aa928b96195d8f3e1b6ff20b612e537166d50b26e91345d0b495239aa936fc98d517aff26b611b6689234966a4ed5f8ba936fc391734482af46ab6c2335d5e9119a9138b8d56da936fbd92b1fe4cb4535526aeaf)))) (br 93 (k 4 8 0x559febd27c4aa7b2b15adb2ccb9) (br 174 (k 7 14 0x34b448b2cc3f9fedb2ce6d9118990b41cff82a7ad31fe5ca6e28688ad7133fd2341edeaf1116a595898c57fada5c9354163a988c52f4ad69898b74bd3991d4c4ff2e44796ea188f2dcb653d43bd90b2dd464f17e9ea0a224952d8ffbd9161918a8ea4a8297a73c38ff2e46e9728e98a5e9cec6c7) (br 75 (k 8 14 0x7daacff2e4689f6c71076894e61b4d252a6c2a92959b6465a29aa4b5717230cd13ed8e92e1ca4aa6113cad4d494d6ae42d073fd232e55e20ed1699134bca1a9f1f3fcfb42d8e92dbc599b62acb957889a635314a8ea749aae4ffab8d153d074452569f6c5c923535111a3432466dcbd256394910b3eecec29b6a4a6ac7b7883dbcab3fcb957891dbd8b2e5615c4ff5252b4d6ae264a730c34b452569e949a972919fe2ccdb1b659a8c8bb18ab48cffbd8a49bb6f4d52b26b6154cb93feae172d129cc3495a793) (k 8 15 0x1dcbd2ccdb2167d9b7572a69a9b77b1565c8ffbdabc7fa2c898b94a9b682b4c9aa926d87fd4c8ecd49ed25a6524db292a99b7632929a9b75751935314b949495414bd2958e524ff54cdb4d46d8b0a23133fe6a91abc2e4d126626919b68596d2e5317db1c3148d2b4d24d63a989115cb4c9e3fd4f16c68a929a9b6af1f67f1867fa468b26a6d8dd494c5294bd639cca4a6a7f9723ed0b22d8f571a24a94e5ca3a6295ad30c9531b629f1348cff9a919a4abc68935b5a9e92b4c264c3344fb89aeeb68c38ea625269e92b1c576f26aa49b62e4ad698d12ccdb1b76f11a4a8b32ad7ad3398db2a69a9666dd5c6897a3b9666d885cd54954cdb15ad327dbc6d8b336eae2e2d11a253cd549b7e95463d)))))
(br 171
(br 156 (br 164 (k 3 4 0x5353d27ad521735) (k 8 15 0x44d610c345c5c82a7a96a4a6295adb0ff82b1c6aacc416568b92b4fa5e59892a5b05355b61b67f98f052944ae0a92d64d5e09146e93d6aa9a1867fb1c62b6e0a36d4a592567f9764f8bf2b4c56d96645d0b4951911330cff82d758e27cdb1aac72ecb3e09b495a46898c3599fe4955a48d2b2ccbb6e857c4d2f48d2542daebd16aaa8bd554dd2d65a62a7a2b29ea9435eb2bd92b44bb8beac33b2574f2c3595be2e414a336e1648dff35)) (br 93 (k 4 7 0x42d2f3ed23232919944fa6a59ae45e9b6ff) (br 75 (k 6 13 0x22697af4db3453518691a624be27531534162683a3235d4985a6a91d84348fa528d15bd8b8ea7441cfb68a6a4f966b910589a5e85b1c6393e9a9b6ff) (br 183 (br 48 (k 5 9 0x23cdb4d5613fcb91b65996e8ca6aa30a389a0e44e167fa46a9a2c85a46899fed3) (k 7 15 0x1352ccdb20e919fe5cabca99b659e4c6d966372a65997a6da6a67226c719e7fb4c5993e6d8b38c6d1aa6d1216d18c6a9af47dacc9f36d463ecff48d1644cff699371ff0b4bd8e731866d8fb48d0b2554954d352267dacc9f166db5187db449f36cfe18691b44b336c7dd253554d163fcfb42d8e4f)) (k 8 14 0x1b7372e4ff10c82a923a92a9a9b659a8c5c9fe2a6d12f4b336d46672267f9f6858bd2b4af1e42642d46c722691abe679fed326a42cc33ed3136e6e5c9fe48d133fda6076a9b44b38c6a9af4b32169f36c42da24f9669a9b7a5518c5414bd639cc42cfb36e6e5c9fe54d3536c91a164f9666da6b5d0b0b46ba4f966474a5a49b69ae954644cff3ed0b6393c2635d9b9fe5c8ff2e5a623a9894b373fd534587fc2c7b3ecdb2625cd744c4a59b9fe5ce954661)))))
(br 174
(br 150
(br 105
(br 201 (k 6 11 0x12b4e54d4445caa655a6e36dfe4320a9292a2d0ff8296464a3a898ff82c7c9da464169a64d8489a568ca2291a167fa3b35) (br 183 (k 5 13 0x619ae98a3b1f4dd1151c61a3b234ec6bc2c62a0e6ba76ff276919715866a8ea2313) (br 207 (k 4 8 0x9aa931f4648fa3a82d347fa3eb0c1c89c4525) (br 213 (k 6 9 0x6dbfd4f4ec82a231320b1d23e7f99e9e8ab4dcff338b95f5533fd2e226d12272b36cfe2f4c5222a18fe971cd8f63) (br 219 (k 5 9 0xff35d3b2769526e95a76afc4d3d10b4652a8e91d82a269e9b763) (br 225 (k 6 13 0x9bc4d1d3fc17a48dd43d51a0a6da7a44626672269d9fe7f1fec71a25e92a399766d88fae4ab54d373fcce2f4db2cc6e42cff1cd8f63) (k 7 15 0xd12f49517a732ecdb0db5c956a9a6e7f99c2e656a49a25e9b6598dcb0972a99fe9720a2f4ad1e9133fd0b22c7f4b8e6c726e5591f5caa62f4db27dfe1664692a5e87aa3276db4153d44cce2570514f1317a9ca8d3d36cfe54cab3fcb926b1d4b85e8fb132e4c33fd8f7b)))))))
(br 99
(br 177 (k 5 8 0xc5414416168c96e628f43f96e31a468598a972229a99262a3a8297a73) (br 189 (k 4 5 0x315052231318b4f17a62a0b1d) (br 207 (k 4 9 0x12342c22cd19aae24ca0a88c4c4169b1d) (br 213 (k 4 8 0x25691a86ff2e53120aa1a231d23a82a2313) (br 219 (k 4 5 0x12350c82a231315a5e98b3120b1d) (k 7 15 0x7db150b18cb718a8ea4a3160a5e9cc9aa325ba16414bd39dbc475652f4eaaa92a92ada82a6a8c96ea3111898c33fc88c4f0e8e87d33d1d4ba2c62a0a50c8f2dca3278633147a594c94d4c547525217052f4e63ed3723a7fc2c62c4edfc3))))))
(br 93 (k 6 10 0x85cdc6526a8e98a82bfc6daacb912b4d66e329053153536dfe55973931234edfe36d565ce1c4ed235ea922fdb62e5676f) (br 87 (k 7 15 0x9db070b3fd0729e7fa226dc4d230ab5e8fb42d3b48da2172952f6566d9676327661a267fa0e91863525352c29bcac91b6cb326a8ea0a628f6c7c3226afab69da8e9192345842d2b2b344bd36cb3b1edca393b2164a97b2b36cb3b1a479f172558db7fa6e63c9559c8b52491a7685cd49f2ccdbb7e4c899f641d2b5c923b0a164ad0b5593b555477fe1c2f4db7f8b35c9569b888c4cff41cfb48edf7b) (k 5 11 0x1f691a169da3ad122d49105899f6919869da628eaf488a1691b6cb3)))))
(br 105 (k 5 9 0x5e95a5acd54d0d55c9ae89b146ac945e9aa88cf44ee4a8c9ff05) (br 99 (k 5 12 0xacacaa6a32629135666add4f525226579fed512b466265c919619ff0524a9e9234adbabd) (br 93 (k 5 9 0x187535845657aa6cdcb917257b544ae77053fc628a36ea7a0c395a6b17444ff4660b63) (k 7 15 0x5696b3553459b753d41491a0e88a0a57e2e42d2341cfb92905446325247fac32b24685a56bd344284b36a97a56b6ec64ec9dc8cfb36c919378b9372f656689662f4b32b5b763cf85a97b35564994454d314d526e958b98cc1485a0e919f725c99613fc92a2f6fc387fc8d3720a88c647dc949e97a82caef6af)))))
(br 177
(br 156 (br 130 (k 5 7 0x18e858fb30e324aca7cde2f852268594d8bcd46b91930d66bd) (k 7 15 0x13511352a22b2b446266b49246b292342c53c4c89a472f1a259b6c32b3b599a8accd6aa5f69abd0d18893259a9214657b45172ce6a14aaccd57aaaad488a9aa4863a2f134ecd75666ac513b439f60ab45cbd63cd52d8989ac4c8d5f83466b133ed465db745b463a2e9d9a91751cff4ad2f48c95c2d1fa68b35eb5483a468ca933d)) (k 8 15 0xab2649529c5c54954da25e8ff6d966a3089b4da25e9b67f2168c9a68b1a25e9666da92af17a599b62f4b336f3e33885cd54954cdbb78ab2cca7d28d15ecbd1f691acca4a872b36d5e11d68d9d495ed531dc3443bb38eea4aa6bdaf4b31f659b6d463149529485c14bd639cc7d8db7f9565c89db4483d3ca730da64d5532a6d136cb3518fb51d2342d1313589a3e85d0c91d846da4659cbd8e970569ba954153d9584abfd372aca34bd3d4157a6d966bb))
(br 183
(br 150 (br 93 (k 4 5 0xab217352168ed2461b6cb3) (br 99 (br 156 (k 4 6 0x20b13105446268fd3d31) (k 7 15 0x3fd0b11d4d686b0c4c7fcbc2d6c336cab898db91a16444bd415f642c71465352dd46264b91bcd1494c36993c59986338c34754f496f653cc3497862276754c8596f714d75630d25699134586453d3237986688bd415f65b8b0c4d0b4bd2e928ac5862644e5e2fdfe25c7b36e46859197da4a3d09588a6a64a4a8e889a86559f6c54954a44e0a3ed7a73)) (k 6 12 0x44d230979735b55445d3e2691a17352267fa1691b6c4d4c9474ff89a0e51d79859f749226474bd2b5b6226d1b8889a1691df4452b51d9a9233fea626b1347692d3))) (k 7 15 0x2267f98691a5f3520adb061d3d239aa4a97923a6a7aafc5c89d244d49a97b054f6262266d97b3550cb7619173ee9e374fb355057fa62c714d4f62e6da921254e95a6ecd43fd316a95a52d24d11ba4eaf58ea30d52d46bab2bd2b66aa6a7a4d4d54f64a17b194960ad313b8b8b9598c5415b63fd234bd179a8dd4f692bb))
(br 105 (br 156 (br 189 (k 5 8 0x1113fcc335c2f4d53166a96c4c44d7aa6a226acf42ce266190744dae7f97b05) (br 213 (k 5 10 0x4952d0b345e266b9867fcd46a8fa9e9644d5ae56af44d57a5a98a92a7ad1) (k 8 15 0x5f626ac95954e767f98735534629355acb45c9af250ff9a8b25ec1422ea336ca3ad6adac31323e85a2ea9d666aaaa7a35e4a2f60b871aa41ece26a929aab93fcc36d85399e7fa3ea3cd52d8992b01f4ecd48d4b46153a592f60a5267bcf14f4ecff30e6a26aa336d13968d792859cd4bd8282b4d72cd7a6a8a32c3135656b354f5054970fc311330cd73fe6a3547d4f4b226ad72b57a2f52d315254f5a24f693b7))) (k 6 12 0x474ff30c83a9b4f4944c53b4aa3a6da0a7f96144543899612ac4aae5533fd2e44cdb255051fe5ca5cc3930b32f5b62b4b94aa7a3fe0abb)) (br 99 (k 8 15 0x44d4f0ffa6a6ad5226ad4f4aaa9a1a261af68bc4d239ab7498c944f62626ac2a7b133ee9e4d5474bdff0526a929174ad236eaf434517899fe8cabe2f4e21179aa0b134c58a4161644d2342d6e42cb751845e6a82a7b1320affbde7c4d5ba3757a534bd4d5aa2338522e85cd4bd828b930cbd4c64b931fe0e262d3e2636cfb42c85a8f9e2274f4753128effd5859b0cfb34525db87fa5e44627a5cf94f2fe64c75313ff9226a5ea0b1326a529325ea0aff4c6732d) (k 6 11 0x4ec5cb5c559731d26a959b6ff0d52ce76a9892b6cb35c9866ba6e1b6d5415ff3920a30db659a56a498554d172cc7f9aabd5267369))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, true), (94, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, true), (94, false), (146, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, true), (110, false), (106, false), (130, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, true), (129, false), (138, false), (132, false), (135, false), (111, false), (144, false), (108, true), (147, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 0 := hmem (97, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
