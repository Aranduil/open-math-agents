import OMAStatements.S_oeis_a308818

-- Reduction oeis-a308818.R3 of A308818, conjecture (ii).
-- Credit: @thatoneguy006
-- Thanks to @thehalvo for the simultaneous residue observation,
-- @JasperFrancois for the prefix certificate approach (PR #274285),
-- and @huynd2210 for tracking later uses of a lookup (PR #302187).

namespace OMA.R_oeis_a308818_R3

-- R contains the early indices that can contribute to a sum at most
-- 16. F S marks a late row whenever both lookups are in S, regardless
-- of the value produced. First bound the direct rows.
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n-1) % n) + a (a (n-2) % n)) →
    let R := {i : ℕ | i < 64 ∧ a i ≤ 14}
    let F := fun S : Set ℕ => {n : ℕ | 64 ≤ n ∧ a (n-1) % n ∈ S ∧ a (n-2) % n ∈ S}
    (F R).encard ≤ (3 : ℕ)

-- Allow two further rows using at least one direct row.
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n-1) % n) + a (a (n-2) % n)) →
    let R := {i : ℕ | i < 64 ∧ a i ≤ 14}
    let F := fun S : Set ℕ => {n : ℕ | 64 ≤ n ∧ a (n-1) % n ∈ S ∧ a (n-2) % n ∈ S}
    let A := F R
    (F (R ∪ A) \ A).encard ≤ (2 : ℕ)

-- A third pass adds no new row.
def H3 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n-1) % n) + a (a (n-2) % n)) →
    let R := {i : ℕ | i < 64 ∧ a i ≤ 14}
    let F := fun S : Set ℕ => {n : ℕ | 64 ≤ n ∧ a (n-1) % n ∈ S ∧ a (n-2) % n ∈ S}
    let D := F (R ∪ F R)
    F (R ∪ D) ⊆ D

lemma lower (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 3)
    (hr : ∀ n : ℕ, 2 ≤ n → a n = a (a (n-1) % n) + a (a (n-2) % n))
    (n : ℕ) : 2 ≤ a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · rw [hr n hn]
      exact (ih (a (n-1) % n) (Nat.mod_lt _ (by omega))).trans (Nat.le_add_right _ _)
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> omega

-- The six omissions from the initial segment are checked by evaluating
-- a short table and proving that every sequence agrees with it.
set_option maxHeartbeats 800000 in
lemma gaps (a : ℕ → ℕ) (h0 : a 0 = 2) (h1 : a 1 = 3)
    (hr : ∀ n : ℕ, 2 ≤ n → a n = a (a (n-1) % n) + a (a (n-2) % n)) :
    ∀ n : ℕ, n < 64 → a n ∉ ({4, 8, 9, 11, 14, 16} : Finset ℕ) := by
  let t : ℕ → ℕ := fun i =>
    [2, 3, 5, 7, 10, 7, 13, 15, 22, 23, 12, 6, 15, 18, 13, 25,
     41, 37, 10, 22, 17, 40, 47, 40, 81, 38, 22, 53, 85, 134, 51, 29,
     156, 215, 23, 47, 46, 35, 69, 98, 144, 81, 108, 116, 102, 37, 47, 37,
     72, 75, 85, 104, 217, 111, 10, 15, 37, 60, 40, 147, 197, 51, 110, 141] |>.getD i 0
  have cert : ∀ j : Fin 64,
      let i := j.val
      t i ∉ ({4, 8, 9, 11, 14, 16} : Finset ℕ) ∧
        (2 ≤ i → t i = t (t (i-1) % i) + t (t (i-2) % i)) := by
    unfold t
    decide
  have agree (i : ℕ) (hi : i < 64) : a i = t i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases two : 2 ≤ i
      · have x := Nat.mod_lt (a (i-1)) (by omega : 0 < i)
        have y := Nat.mod_lt (a (i-2)) (by omega : 0 < i)
        rw [hr i two, ih _ x (x.trans hi), ih _ y (y.trans hi),
          ih (i-1) (by omega) (by omega), ih (i-2) (by omega) (by omega)]
        exact ((cert ⟨i, hi⟩).2 two).symm
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h0
      · exact h1
  intro n hn
  rw [agree n hn]
  exact (cert ⟨n, hn⟩).1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308818.main := by
  intro direct second stable a h0 h1 hr
  let R := {i : ℕ | i < 64 ∧ a i ≤ 14}
  let F := fun S : Set ℕ => {n : ℕ | 64 ≤ n ∧ a (n-1) % n ∈ S ∧ a (n-2) % n ∈ S}
  let A := F R
  let D := F (R ∪ A)
  have closed : F (R ∪ D) ⊆ D := stable a h0 h1 hr
  have count : D.encard ≤ ((2 : ℕ) : ENat) + ((3 : ℕ) : ENat) :=
    (Set.encard_le_encard_sdiff_add_encard D A).trans
      (add_le_add (second a h0 h1 hr) (direct a h0 h1 hr))
  have marked (n : ℕ) (late : 64 ≤ n) (small : a n ≤ 16) : n ∈ D := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have parent (i : ℕ) (hi : i < n) (hv : a i ≤ 14) : i ∈ R ∪ D := by
        by_cases early : i < 64
        · exact Or.inl ⟨early, hv⟩
        exact Or.inr (ih i hi (by omega) (by omega))
      have x := lower a h0 h1 hr (a (n-1) % n)
      have y := lower a h0 h1 hr (a (n-2) % n)
      rw [hr n (by omega)] at small
      exact closed ⟨late, parent _ (Nat.mod_lt _ (by omega)) (by omega),
        parent _ (Nat.mod_lt _ (by omega)) (by omega)⟩
  let T : Finset ℕ := {4, 8, 9, 11, 14, 16}
  have six : T.card = 6 := by unfold T; decide
  have limits (m : ℕ) (hm : m ∈ T) : 1 < m ∧ m ≤ 16 := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  by_contra! hits
  have cover : (↑T : Set ℕ) ⊆ a '' D := by
    intro m hm
    change m ∈ T at hm
    obtain ⟨n, rfl⟩ := hits m (limits m hm).1
    have late : 64 ≤ n := by
      by_contra! early
      exact gaps a h0 h1 hr n early hm
    exact ⟨n, marked n late (limits _ hm).2, rfl⟩
  have bound := (Set.encard_le_encard cover).trans ((Set.encard_image_le a D).trans count)
  rw [Set.encard_coe_eq_coe_finsetCard, six, ← Nat.cast_add] at bound
  have bad : (6 : ℕ) ≤ 2 + 3 := by exact_mod_cast bound
  omega

end OMA.R_oeis_a308818_R3
