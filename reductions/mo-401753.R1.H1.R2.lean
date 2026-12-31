import OMAReductions.R_mo_401753_R1

-- Reduction mo-401753.R1.H1.R2 of step mo-401753.R1.H1
-- Credit: @TheBeems
namespace OMA.R_mo_401753_R1_H1_R2

open OMA.S_mo_401753

/-- Finite Ramsey thinning for the Boolean tables indexed by pairs up to n,
simultaneously for subset sizes four through n. Independent of the game. -/
def H1 : Prop :=
  ∀ n b : ℕ, ∃ M : ℕ, ∀ A : Finset ℕ, M ≤ A.card →
    ∀ c : Finset ℕ → ℕ → ℕ → Prop, ∃ B : Finset ℕ, B ⊆ A ∧ n + b ≤ B.card ∧
      ∀ T : Finset ℕ, T ⊆ B → 4 ≤ T.card → T.card ≤ n →
        ∀ i j : ℕ, i ≤ n → j ≤ n → c T i j →
          ∀ U : Finset ℕ, U ⊆ B → U.card = T.card → c U i j

/-- For each horizon, bound homogeneous attacks on arbitrarily long chains.
Only one counterinstance per pair and size is required on a large subchain.
Different pairs may fail on different subsets. -/
def H2 : Prop :=
  let slot (T : Finset ℕ) (a : ℕ) : ℕ := (T.filter fun x => x < a).card
  let attack (T : Finset ℕ) (i j : ℕ) : Prop :=
    ∃ (L : Set (Multiset ℕ)) (a b : ℕ), IsPSet L ∧
      slot T a = i ∧ slot T b = j ∧
      a ::ₘ b ::ₘ 0 ≤ T.val ∧ 0 < b ∧ b ≤ a ∧
      (if a = b then T.val.erase a else (a - b) ::ₘ T.val.erase a) ∈ L
  ∀ n : ℕ, ∃ b : ℕ, ∀ M : ℕ, ∃ A : Finset ℕ, M ≤ A.card ∧
    (∀ x ∈ A, 0 < x) ∧ (∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ∣ y) ∧
    ∀ B : Finset ℕ, B ⊆ A → n + b ≤ B.card →
      ∀ k : ℕ, 4 ≤ k → k ≤ n → ∀ i j : ℕ, i ≤ n → j ≤ n →
        ∃ U : Finset ℕ, U ⊆ B ∧ U.card = k ∧ ¬ attack U i j

theorem main : H1 → H2 → OMA.R_mo_401753_R1.H1 := by
  intro ramsey avoid n
  let slot (T : Finset ℕ) (a : ℕ) : ℕ := (T.filter fun x => x < a).card
  let attack (T : Finset ℕ) (i j : ℕ) : Prop :=
    ∃ (L : Set (Multiset ℕ)) (a b : ℕ), IsPSet L ∧
      slot T a = i ∧ slot T b = j ∧
      a ::ₘ b ::ₘ 0 ≤ T.val ∧ 0 < b ∧ b ≤ a ∧
      (if a = b then T.val.erase a else (a - b) ::ₘ T.val.erase a) ∈ L
  obtain ⟨b, hb⟩ := avoid n
  obtain ⟨M, hM⟩ := ramsey n b
  obtain ⟨A, hA, pos, chain, bad⟩ := hb M
  obtain ⟨B, hBA, hB, mono⟩ := hM A hA attack
  obtain ⟨S, hSB, hS⟩ := Finset.exists_subset_card_eq (show n ≤ B.card by omega)
  have sub : S ⊆ A := fun _ hx => hBA (hSB hx)
  refine ⟨S, hS.ge, fun x hx => pos x (sub hx),
    fun x hx y hy => chain x (sub hx) y (sub hy), ?_⟩
  intro L hL T hTS h4
  have hTB : T ⊆ B := fun _ hx => hSB (hTS hx)
  have htn : T.card ≤ n := (Finset.card_le_card hTS).trans hS.le
  have bound (x : ℕ) : slot T x ≤ n :=
    (Finset.card_filter_le T (fun z => z < x)).trans htn
  apply (hL T.val).mpr
  intro q move hq
  obtain ⟨a, d, had, hd, hda, rfl⟩ := move
  have hit : attack T (slot T a) (slot T d) :=
    ⟨L, a, d, hL, rfl, rfl, had, hd, hda, hq⟩
  obtain ⟨U, hu, he, stop⟩ :=
    bad B hBA hB T.card h4 htn (slot T a) (slot T d) (bound a) (bound d)
  exact stop (mono T hTB h4 htn _ _ (bound a) (bound d) hit U hu he)

end OMA.R_mo_401753_R1_H1_R2