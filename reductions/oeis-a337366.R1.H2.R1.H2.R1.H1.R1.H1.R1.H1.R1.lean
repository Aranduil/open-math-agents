import OMAReductions.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a337366.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step oeis-a337366.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @oneski

/-!
The first group contains eleven products, identified by their last composite.
The positive table below discharges indices 113, 116, 117, 123, 125, 127, 128, 130.
The remaining product indices are 118, 122, 124.

The product for each index is B*T^3. A witness for B*q^3 with q dividing T
gives a witness for the full product. Conversely the full product fits with q = T.
The coefficient identities are verified against the actual table in the import.
-/

namespace OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Index 118, last composite 155.
def H1 : Prop :=
  ∃ x y z : ℕ,
    112088446160941621243336437180610260 * 574512347426088430740246444138419174698326687744000000000000^3 =
      x^3 + y^3 + z^3

-- Index 122, last composite 160.
def H2 : Prop :=
  ∃ x y z : ℕ,
    5084238510821844488246704676814830885050 * 13788296338226122337765914659322060192759840505856000000000000^3 =
      x^3 + y^3 + z^3

-- Index 124, last composite 162.
def H3 : Prop :=
  ∃ x y z : ℕ,
    403663549063360053887261997024996024900 * 951392447337602441305848111493222153300428994904064000000000000^3 =
      x^3 + y^3 + z^3

theorem checked_rows (row : ℕ → ℕ × ℕ) (ms : List ℕ)
    (w : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (cover : w.map Prod.fst = ms)
    (verify : ∀ t ∈ w, let q := t.2.1
      let x := t.2.2.1
      let y := t.2.2.2.1
      let z := t.2.2.2.2
      q ∣ (row t.1).2 ∧ (row t.1).1 * q^3 = x^3 + y^3 + z^3) :
    ∀ u ∈ ms, ∃ q : ℕ, q ∣ (row u).2 ∧ ∃ x y z : ℕ, (row u).1 * q^3 = x^3 + y^3 + z^3 := by
  intro u hu
  rw [← cover, List.mem_map] at hu
  obtain ⟨⟨a, q, x, y, z⟩, h, rfl⟩ := hu
  have v := verify _ h
  exact ⟨q, v.1, x, y, z, v.2⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem known_rows :
  let row := fun m : ℕ =>
    let ps := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] : List ℕ)
    let E := fun p : ℕ => m/p + m/p^2 + m/p^3 + m/p^4 + m/p^5 + m/p^6 + m/p^7 + m/p^8 - 1
    ((ps.map fun p => p^(E p % 3)).prod, (ps.map fun p => p^(E p / 3)).prod)
  ∀ u ∈ ([148, 153, 154, 161, 164, 166, 168, 170] : List ℕ), ∃ q : ℕ, q ∣ (row u).2 ∧ ∃ x y z : ℕ,
    (row u).1 * q^3 = x^3 + y^3 + z^3 := by
  refine checked_rows _ _
    [(148, 5040, 110049388639429, 64078300171067, 4554796624272),
     (153, 117, 11714512691408, 8888570784639, 6461781631051),
     (154, 16120, 1146309824083684, 989605001959645, 821181663726691),
     (161, 210, 771211485296827, 539290785767510, 195908824180173),
     (164, 780, 381898932139109, 88381855194516, 83809350956635),
     (166, 29, 5874524978230, 5538732319589, 4783214790783),
     (168, 17952, 3744592952685936, 2912380884724559, 2272472897127601),
     (170, 810, 13490951296427, 5918484583440, 3816789556573)] ?_ ?_
  · decide +kernel
  · decide +kernel

theorem scale_iff (B T : ℕ) :
    (∃ q : ℕ, q ∣ T ∧ ∃ x y z : ℕ, B * q^3 = x^3 + y^3 + z^3) ↔
    ∃ x y z : ℕ, B * T^3 = x^3 + y^3 + z^3 := by
  exact ⟨OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H1_R1.lift_row rfl, fun w => ⟨T, dvd_refl T, w⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exact_split : OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  let row := fun m : ℕ =>
    let ps := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] : List ℕ)
    let E := fun p : ℕ => m/p + m/p^2 + m/p^3 + m/p^4 + m/p^5 + m/p^6 + m/p^7 + m/p^8 - 1
    ((ps.map fun p => p^(E p % 3)).prod, (ps.map fun p => p^(E p / 3)).prod)
  let P := fun m => ∃ q : ℕ, q ∣ (row m).2 ∧ ∃ x y z : ℕ,
    (row m).1 * q^3 = x^3 + y^3 + z^3
  have h1 : P 155 ↔ H1 := by
    have eq : row 155 = (112088446160941621243336437180610260, 574512347426088430740246444138419174698326687744000000000000) := by
      unfold row
      decide +kernel
    unfold P
    rw [eq]
    exact scale_iff _ _
  have h2 : P 160 ↔ H2 := by
    have eq : row 160 = (5084238510821844488246704676814830885050, 13788296338226122337765914659322060192759840505856000000000000) := by
      unfold row
      decide +kernel
    unfold P
    rw [eq]
    exact scale_iff _ _
  have h3 : P 162 ↔ H3 := by
    have eq : row 162 = (403663549063360053887261997024996024900, 951392447337602441305848111493222153300428994904064000000000000) := by
      unfold row
      decide +kernel
    unfold P
    rw [eq]
    exact scale_iff _ _
  have cover : ∀ m ∈ ([148, 153, 154, 155, 160, 161, 162, 164, 166, 168, 170] : List ℕ),
      m ∈ ([148, 153, 154, 161, 164, 166, 168, 170] : List ℕ) ∨ m = 155 ∨ m = 160 ∨ m = 162 := by
    decide +kernel
  change (∀ m ∈ ([148, 153, 154, 155, 160, 161, 162, 164, 166, 168, 170] : List ℕ), P m) ↔ _
  constructor
  · intro h
    exact ⟨h1.mp (h 155 (by decide)), h2.mp (h 160 (by decide)), h3.mp (h 162 (by decide))⟩
  · rintro ⟨p1, p2, p3⟩ m hm
    rcases cover m hm with ok | rfl | rfl | rfl
    · exact known_rows m ok
    · exact h1.mpr p1
    · exact h2.mpr p2
    · exact h3.mpr p3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p1 p2 p3
  exact exact_split.mpr ⟨p1, p2, p3⟩

end OMA.R_oeis_a337366_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
