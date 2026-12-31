import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Lossless 4-way split of H3.R1.H3 (b.count 1 = 2, a.count 2 = 1, 3 notin a)
-- Credit: @pokemonlover1234
--
-- Splits aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- into four disjoint terminal cases by max(c) and remaining-entry parity:
--   H1: max(c) = 3 (all y in c satisfy y <= 3);
--   H2: max(c) = 4 (4 in c and all y in c satisfy y <= 4);
--   H3: max(c) >= 5 with all remaining non-leaf entries of b and c even;
--   H4: max(c) >= 5 with at least one remaining non-leaf entry of b or c odd.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_exists_max {m : Multiset ℕ} (hm : m ≠ 0) :
    ∃ u ∈ m, ∀ x ∈ m, x ≤ u := by
  induction m using Multiset.induction_on with
  | empty => exact (hm rfl).elim
  | cons a s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      exact ⟨a, Multiset.mem_cons_self _ _, fun x hx => by simp at hx; omega⟩
    · rcases ih hs0 with ⟨u, hu, hmax⟩
      by_cases hau : a ≤ u
      · exact ⟨u, Multiset.mem_cons_of_mem hu, fun x hx =>
          (Multiset.mem_cons.mp hx).elim (fun h => h ▸ hau) (hmax x)⟩
      · exact ⟨a, Multiset.mem_cons_self _ _, fun x hx =>
          (Multiset.mem_cons.mp hx).elim (fun h => h ▸ le_rfl) (fun h => le_trans (hmax x h) (by omega))⟩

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
    b.count 1 = 2 →
    (∀ y ∈ c, y ≤ 3) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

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
    b.count 1 = 2 →
    4 ∈ c →
    (∀ y ∈ c, y ≤ 4) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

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
    b.count 1 = 2 →
    (∃ w ∈ b, ∃ v ∈ c, 5 ≤ v ∧ (∀ x ∈ b, x ≤ w) ∧ (∀ y ∈ c, y ≤ v) ∧
      (∀ x ∈ ((b.erase w).erase 1).erase 1, Even x) ∧ (∀ y ∈ c.erase v, Even y)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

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
    b.count 1 = 2 →
    (∃ w ∈ b, ∃ v ∈ c, 5 ≤ v ∧ (∀ x ∈ b, x ≤ w) ∧ (∀ y ∈ c, y ≤ v) ∧
      ((∃ x ∈ ((b.erase w).erase 1).erase 1, Odd x) ∨ (∃ y ∈ c.erase v, Odd y))) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3na hone hlarge hb1 hal hbl hcl hlcm
  have hb_ne : b ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hab; omega
  have hc_ne : c ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hac; omega
  rcases multiset_exists_max hb_ne with ⟨w, hw_in, hb_max⟩
  rcases multiset_exists_max hc_ne with ⟨v, hv_in, hc_max⟩
  by_cases hv3 : v ≤ 3
  · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3na hone hlarge hb1
      (fun y hy => le_trans (hc_max y hy) hv3) hal hbl hcl hlcm
  · by_cases hv4 : v = 4
    · subst hv4
      exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3na hone hlarge hb1
        hv_in hc_max hal hbl hcl hlcm
    · have hv5 : 5 ≤ v := by omega
      by_cases hodd : (∃ x ∈ ((b.erase w).erase 1).erase 1, Odd x) ∨ (∃ y ∈ c.erase v, Odd y)
      · exact h4 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3na hone hlarge hb1
          ⟨w, hw_in, v, hv_in, hv5, hb_max, hc_max, hodd⟩ hal hbl hcl hlcm
      · have hbev : ∀ x ∈ ((b.erase w).erase 1).erase 1, Even x := fun x hx =>
          Nat.not_odd_iff_even.mp (fun ho => hodd (Or.inl ⟨x, hx, ho⟩))
        have hcev : ∀ y ∈ c.erase v, Even y := fun y hy =>
          Nat.not_odd_iff_even.mp (fun ho => hodd (Or.inr ⟨y, hy, ho⟩))
        exact h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3na hone hlarge hb1
          ⟨w, hw_in, v, hv_in, hv5, hb_max, hc_max, hbev, hcev⟩ hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
