import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction R1 for H3.R1.H2 (4 <= q <= t, 3 <= b.count 1 boundary): 4-way split by black-side structure
-- Credit: @pokemonlover1234
--
-- Lossless 4-way split of aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- by the structure of the black-vertex multiset c (with max element v = max(c)):
-- H1: C = (v, 2^k) (every element of c.erase v equals 2).
-- H2: max(c) = 3 and 3 in c.erase 3 (includes C = (3, 3, 2^k), C = 3^m, and mixed {2, 3} covers).
-- H3: 4 <= max(c) and 3 in c.erase (max c) (reserved-3 2-edge Helly regime with v >= 4).
-- H4: 4 <= max(c), 3 notin c.erase (max c), and exists y in c.erase (max c) with 4 <= y (no-3 E1 Helly regime).
-- Splitting keeps every child proof well below the 16 GiB / 4-thread CI memory budget.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Case 1 of H3.R1.H2: C = (v, 2^k), where every element of c other than its maximum v equals 2. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 = 1 →
    3 ∉ a →
    1 ∈ b ∧ 1 ∉ c →
    (∃ w ∈ b, ∃ v ∈ c, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v) →
    3 ≤ b.count 1 →
    ((b.count 1 = 3 ∧ 2 ∉ b) ∨ 2 ∉ c ∨ (∀ y ∈ c, y ≤ 3) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 4))) →
    (∃ v ∈ c, (∀ y ∈ c, y ≤ v) ∧ (∀ y ∈ c.erase v, y = 2)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Case 2a of H3.R1.H2: max(c) = 3 and 3 in c.erase 3 (at least two 3s in c, all elements <= 3). -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 = 1 →
    3 ∉ a →
    1 ∈ b ∧ 1 ∉ c →
    (∃ w ∈ b, ∃ v ∈ c, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v) →
    3 ≤ b.count 1 →
    ((b.count 1 = 3 ∧ 2 ∉ b) ∨ 2 ∉ c ∨ (∀ y ∈ c, y ≤ 3) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 4))) →
    ((∀ y ∈ c, y ≤ 3) ∧ 3 ∈ c ∧ 3 ∈ c.erase 3) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Case 2b of H3.R1.H2: 4 <= max(c) and 3 in c.erase (max c). -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 = 1 →
    3 ∉ a →
    1 ∈ b ∧ 1 ∉ c →
    (∃ w ∈ b, ∃ v ∈ c, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v) →
    3 ≤ b.count 1 →
    ((b.count 1 = 3 ∧ 2 ∉ b) ∨ 2 ∉ c ∨ (∀ y ∈ c, y ≤ 3) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 4))) →
    (∃ v ∈ c, (∀ y ∈ c, y ≤ v) ∧ 4 ≤ v ∧ 3 ∈ c.erase v) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Case 3 of H3.R1.H2: 4 <= max(c), 3 notin c.erase (max c), and exists y in c.erase (max c) with 4 <= y. -/
def H4 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 = 1 →
    3 ∉ a →
    1 ∈ b ∧ 1 ∉ c →
    (∃ w ∈ b, ∃ v ∈ c, 3 ≤ w ∧ 3 ≤ v ∧ 7 ≤ w + v) →
    3 ≤ b.count 1 →
    ((b.count 1 = 3 ∧ 2 ∉ b) ∨ 2 ∉ c ∨ (∀ y ∈ c, y ≤ 3) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 4))) →
    (∃ v ∈ c, (∀ y ∈ c, y ≤ v) ∧ 4 ≤ v ∧ 3 ∉ c.erase v ∧ (∃ y ∈ c.erase v, 4 ≤ y)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3a hone hlarge hb1 hbdry hal hbl hcl hlcm
  have hc_ne : c.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (by omega))
  let v := c.toFinset.max' hc_ne
  have hv_in : v ∈ c := Multiset.mem_toFinset.mp (Finset.max'_mem _ hc_ne)
  have hv_max : ∀ y ∈ c, y ≤ v := fun y hy => Finset.le_max' _ y (Multiset.mem_toFinset.mpr hy)
  have ⟨_, _, v0, hv0_in, _, hv0_3, _⟩ := hlarge
  have hv3 : 3 ≤ v := le_trans hv0_3 (hv_max v0 hv0_in)
  by_cases hc_all2 : ∀ y ∈ c.erase v, y = 2
  · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3a hone hlarge hb1 hbdry
      ⟨v, hv_in, hv_max, hc_all2⟩ hal hbl hcl hlcm
  · by_cases h3_er : 3 ∈ c.erase v
    · by_cases hv4 : 4 ≤ v
      · exact h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3a hone hlarge hb1 hbdry
          ⟨v, hv_in, hv_max, hv4, h3_er⟩ hal hbl hcl hlcm
      · have hv3_eq : v = 3 := by omega
        exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3a hone hlarge hb1 hbdry
          ⟨fun y hy => by have := hv_max y hy; omega, hv3_eq ▸ hv_in, hv3_eq ▸ h3_er⟩ hal hbl hcl hlcm
    · push Not at hc_all2
      rcases hc_all2 with ⟨y2, hy2_in, hy2_ne2⟩
      have hy2_pos : 0 < y2 := hc.1 y2 (Multiset.mem_of_mem_erase hy2_in)
      have hy2_ne1 : y2 ≠ 1 := fun h => hone.2 (h ▸ Multiset.mem_of_mem_erase hy2_in)
      have hy2_ne3 : y2 ≠ 3 := fun h => h3_er (h ▸ hy2_in)
      have hy2_ge4 : 4 ≤ y2 := by omega
      have hv4 : 4 ≤ v := le_trans hy2_ge4 (hv_max y2 (Multiset.mem_of_mem_erase hy2_in))
      exact h4 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3a hone hlarge hb1 hbdry
        ⟨v, hv_in, hv_max, hv4, h3_er, ⟨y2, hy2_in, hy2_ge4⟩⟩ hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
