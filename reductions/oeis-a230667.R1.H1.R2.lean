import OMAReductions.R_oeis_a230667_R1

-- Reduction oeis-a230667.R1.H1.R2 of step oeis-a230667.R1.H1
-- Credit: @Gonhog-Creator

/-!
Covered/uncovered split of the m % 20 in {1,19} classes at modulus 420.
For each of the 42 classes c mod 420 with c % 20 in {1,19}: if some i < 6 has
7 | c + 2i and (c + 2i) % 3 != 1, then m + 2i is composite (m + 2i >= 17 > 7) and
2^(m+2i-1) mod 7 != 1 (ord_7(2)=3), hence fails Good - such classes are
''covered'' (H1, 24 classes, each provable by that certificate). The other 18
classes are the open residual (H2). Classification verified externally and
consistent with note 1219442.
-/

namespace OMA.R_oeis_a230667_R1_H1_R2

open OMA.S_oeis_a230667

private def Covered : List ℕ := [19,21,59,61,99,101,119,139,141,159,161,179,181,199,201,221,239,241,279,281,319,321,361,399]

private def Uncovered : List ℕ := [1,39,41,79,81,121,219,259,261,299,301,339,341,359,379,381,401,419]

private theorem cover_cert :
    (List.filter (fun c => decide (c % 20 = 1 ∨ c % 20 = 19)) (List.range 420)).all
      (fun c => decide (c ∈ Covered) || decide (c ∈ Uncovered)) = true := by
  decide +kernel

/-- Covered classes mod 420 (some term is composite and fails Fermat mod 7). -/
def H1 : Prop := ∀ m : ℕ, 17 ≤ m →
    m % 420 ∈ ([19,21,59,61,99,101,119,139,141,159,161,179,181,199,201,221,239,241,279,281,319,321,361,399] : List ℕ) →
    ¬ ∀ i : ℕ, i < 6 → OMA.S_oeis_a230667.Good (m + 2 * i)

/-- Uncovered residual classes mod 420. -/
def H2 : Prop := ∀ m : ℕ, 17 ≤ m →
    m % 420 ∈ ([1,39,41,79,81,121,219,259,261,299,301,339,341,359,379,381,401,419] : List ℕ) →
    ¬ ∀ i : ℕ, i < 6 → OMA.S_oeis_a230667.Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230667_R1.H1 := by
  intro h1 h2 m hm17 hm20
  have hm420 : m % 420 < 420 := Nat.mod_lt _ (by decide : 0 < 420)
  have hmod : m % 420 % 20 = m % 20 := Nat.mod_mod_of_dvd m (by decide : 20 ∣ 420)
  have hmem : m % 420 ∈
      List.filter (fun c => decide (c % 20 = 1 ∨ c % 20 = 19)) (List.range 420) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hm420, ?_⟩
    rw [hmod]
    simp only [decide_eq_true_eq]
    exact hm20
  have hs := List.all_eq_true.mp cover_cert _ hmem
  rcases Bool.or_eq_true _ _ |>.mp hs with ha | hb
  · exact h1 m hm17 (of_decide_eq_true ha)
  · exact h2 m hm17 (of_decide_eq_true hb)

end OMA.R_oeis_a230667_R1_H1_R2
