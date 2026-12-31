import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R3

-- Reduction LeinsterGroup.infinitely_many_leinster_groups.R3.H2.R2 of step LeinsterGroup.infinitely_many_leinster_groups.R3.H2
-- Credit: @Gonhog-Creator

/-!
Threshold split at n = 907680 of the unboundedness claim for
Leinster-group orders. The band n <= 907680 is witnessed by a single
known nonabelian Leinster group: A5 x C_15128 of order 907680. Its
normal subgroups have coprime-order product form H1 x H2, so the
normal-subgroup order sum is (1 + 60) * sigma(15128) = 61 * 29760 =
1815360 = 2 * 907680 as required. H2 is the unbounded tail, the true
infinitude core.
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2

open LeinsterGroup in
/-- Band n <= 907680, witnessed by A5 x C_15128. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 907680 → n % 2 ≠ 0 →
      ¬ ∀ G : Type, ∀ (_ : Group G) (_ : Fintype G),
        IsLeinster G → Fintype.card G < n

open LeinsterGroup in
/-- Unbounded tail: the infinitude core. -/
def H2 : Prop := ∀ n : ℕ, 907680 < n → n % 2 ≠ 0 →
      ¬ ∀ G : Type, ∀ (_ : Group G) (_ : Fintype G),
        IsLeinster G → Fintype.card G < n

theorem main : H1 → H2 → OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3.H2 := by
  intro h1 h2 hcon
  obtain ⟨n, hodd, hb⟩ := hcon
  by_cases hle : n ≤ 907680
  · exact h1 n hle hodd hb
  · exact h2 n (Nat.lt_of_not_ge hle) hodd hb

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2
