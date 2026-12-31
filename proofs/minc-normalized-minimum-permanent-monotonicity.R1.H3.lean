import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R1

-- Proof of step minc-normalized-minimum-permanent-monotonicity.R1.H3
-- Credit: @zebramaster

/-!
Positivity and bipartition connectivity of permanent-minimizing regular (0,1)-matrices

For any `k`-regular `(0,1)`-matrix `A` with `1 ≤ k`, double-counting ones across column subsets
verifies Hall's marriage condition and yields a permutation `σ` with `∀ j, A (σ j) j = 1`, hence
`0 < A.permanent`.

When `2 ≤ k` and `A` minimizes the permanent over `regular v k`, suppose a nontrivial row subset
`S` had no column meeting both `S` and `Sᶜ`, so a one at `(i, j)` has `i ∈ S ↔ σ j ∈ S`. Pick
`j₁`, `j₂` with `σ j₁ ∈ S`, `σ j₂ ∉ S`, and a second one `(a₂, j₂)` in column `j₂`. Switching the
ones at `(σ j₁, j₁)`, `(a₂, j₂)` to `(σ j₁, j₂)`, `(a₂, j₁)` gives `B ∈ regular v k`. Counting the
columns sent into `S` shows that the permutations supported on `B` inject into those supported on
`A` other than `σ`, contradicting minimality of `A.permanent`.
-/

namespace OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H3

open Finset Equiv OMA.S_minc_normalized_minimum_permanent_monotonicity

private lemma exists_perm_of_regular {v k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin v) (Fin v) ℕ} (hA : A ∈ regular v k) :
    ∃ σ : Perm (Fin v), ∀ j, A (σ j) j = 1 := by
  have hc : ∀ f : Fin v → ℕ, (∀ i, f i ≤ 1) → ∑ i, f i = k → (univ.filter (f · = 1)).card = k :=
    fun f hf h => by
      rw [card_filter, ← h]
      exact sum_congr rfl fun i _ => by have := hf i; split_ifs <;> omega
  obtain ⟨f, hf, hm⟩ :=
      (all_card_le_biUnion_card_iff_exists_injective fun j => univ.filter (A · j = 1)).mp fun I => by
    refine Nat.le_of_mul_le_mul_right
      (card_mul_le_card_mul (fun j i => A i j = 1) (fun j hj => ?_) fun i _ => ?_) hk
    · refine (hc _ (hA.1 · j) (hA.2.2 j)).ge.trans (card_le_card fun i hi => ?_)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, hj, hi⟩, (mem_filter.mp hi).2⟩
    · exact (card_le_card (filter_subset_filter _ (subset_univ I))).trans
        (hc _ (hA.1 i) (hA.2.1 i)).le
  exact ⟨ofBijective f (Finite.injective_iff_bijective.mp hf), fun j => (mem_filter.mp (hm j)).2⟩

private lemma permanent_eq_card_perms {v : ℕ} {M : Matrix (Fin v) (Fin v) ℕ}
    (hM : ∀ i j, M i j ≤ 1) :
    M.permanent = (univ.filter fun σ : Perm (Fin v) => ∀ j, M (σ j) j = 1).card := by
  rw [Matrix.permanent, card_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · exact prod_eq_one fun j _ => h j
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (by have := hM (σ j) j; omega)

private lemma min_permanent_pos_and_connected :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H3 := by
  intro v k hk A hA hmin
  obtain ⟨σ, hσ⟩ := exists_perm_of_regular hk hA
  have hσA : σ ∈ univ.filter fun σ : Perm (Fin v) => ∀ j, A (σ j) j = 1 := by simpa
  refine ⟨permanent_eq_card_perms hA.1 ▸ card_pos.mpr ⟨σ, hσA⟩, fun hk2 S hS hSu => ?_⟩
  by_contra! hc
  have hP : ∀ i j, A i j = 1 → (i ∈ S ↔ σ j ∈ S) := fun i j h =>
    ⟨hc j i _ h (hσ j), hc j _ i (hσ j) h⟩
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by simpa [eq_univ_iff_forall] using hSu
  obtain ⟨j₁, rfl⟩ := σ.surjective a
  obtain ⟨j₂, rfl⟩ := σ.surjective b
  have hj : j₁ ≠ j₂ := fun h => hb (h ▸ ha)
  obtain ⟨a₂, h2, hne⟩ : ∃ a, A a j₂ = 1 ∧ a ≠ σ j₂ := by
    by_contra! h
    have := Fintype.sum_eq_single (σ j₂) (f := (A · j₂)) fun i hi => by
      have := hA.1 i j₂
      have := mt (h i) hi
      omega
    have := hA.2.2 j₂
    have := hA.1 (σ j₂) j₂
    omega
  have ha₂ : a₂ ∉ S := fun h => hb ((hP _ _ h2).mp h)
  have z1 : A (σ j₁) j₂ = 0 := by
    have : A (σ j₁) j₂ ≠ 1 := fun h => hb ((hP _ _ h).mp ha)
    have := hA.1 (σ j₁) j₂
    omega
  have z2 : A a₂ j₁ = 0 := by
    have : A a₂ j₁ ≠ 1 := fun h => ha₂ ((hP _ _ h).mpr ha)
    have := hA.1 a₂ j₁
    omega
  let π i : Perm (Fin v) := if i = σ j₁ ∨ i = a₂ then swap j₁ j₂ else 1
  let B : Matrix (Fin v) (Fin v) ℕ := Matrix.of fun i j => A i (π i j)
  have hfix : ∀ i j, j ≠ j₁ → j ≠ j₂ → B i j = A i j := fun i j x y => by
    simp only [B, π, Matrix.of_apply]
    split_ifs <;> simp [swap_apply_of_ne_of_ne x y]
  have hB : B ∈ regular v k := by
    refine ⟨fun i _ => hA.1 i _, fun i => (Equiv.sum_comp (π i) (A i)).trans (hA.2.1 i), fun j => ?_⟩
    by_cases h : j = j₁ ∨ j = j₂
    · refine (sum_congr rfl fun i _ => ?_).trans
        ((Equiv.sum_comp (swap (σ j₁) a₂) (A · j)).trans (hA.2.2 j))
      obtain rfl | x := eq_or_ne i (σ j₁)
      · rcases h with rfl | rfl <;> simp [B, π, *]
      obtain rfl | y := eq_or_ne i a₂
      · rcases h with rfl | rfl <;> simp [B, π, *]
      simp [B, π, x, y, swap_apply_of_ne_of_ne x y]
    · push Not at h
      exact (sum_congr rfl fun i _ => hfix i j h.1 h.2).trans (hA.2.2 j)
  let Φ (τ : Perm (Fin v)) := if τ j₁ = a₂ then τ * swap j₁ j₂ else τ
  have key : ∀ τ : Perm (Fin v), (∀ j, B (τ j) j = 1) →
      (∀ j, A (Φ τ j) j = 1) ∧ (Φ τ j₁ = σ j₁ ↔ τ j₁ = a₂) ∧ Φ τ ≠ σ := by
    intro τ h
    have hmid : ∀ j, j ≠ j₁ → j ≠ j₂ → A (τ j) j = 1 := fun j x y => hfix _ j x y ▸ h j
    have hsum := Fintype.sum_eq_add
      (f := fun j => (if τ j ∈ S then 1 else 0 : ℤ) - if σ j ∈ S then 1 else 0) j₁ j₂ hj
      fun j x => sub_eq_zero.mpr (if_congr (hP _ _ (hmid j x.1 x.2)) rfl rfl)
    simp only [sum_sub_distrib, Equiv.sum_comp τ fun i => if i ∈ S then (1 : ℤ) else 0,
      Equiv.sum_comp σ fun i => if i ∈ S then (1 : ℤ) else 0, sub_self, if_pos ha, if_neg hb] at hsum
    have hS : τ j₁ ∈ S ↔ τ j₂ ∉ S := by split_ifs at hsum <;> simp [*] <;> omega
    by_cases c : τ j₁ = a₂
    · have e : Φ τ = τ * swap j₁ j₂ := if_pos c
      have m : τ j₂ ∈ S := by simpa [c, ha₂] using hS
      have t2 : τ j₂ = σ j₁ := by
        by_contra d
        have d' : τ j₂ ≠ a₂ := fun e => ha₂ (e ▸ m)
        exact hb ((hP _ _ (by simpa [B, π, d, d'] using h j₂)).mp m)
      refine ⟨fun j => ?_, by simp [e, t2, c], fun q => hne (by rw [← c, ← q, e]; simp)⟩
      rw [e]
      obtain rfl | x := eq_or_ne j j₁
      · simp [t2, hσ]
      obtain rfl | y := eq_or_ne j j₂
      · simp [c, h2]
      simpa [swap_apply_of_ne_of_ne x y] using hmid j x y
    · have e : Φ τ = τ := if_neg c
      have d1 : τ j₁ ≠ σ j₁ := fun d => by simpa [B, π, d, z1] using h j₁
      have m1 : A (τ j₁) j₁ = 1 := by simpa [B, π, d1, c] using h j₁
      have n2 := hS.mp ((hP _ _ m1).mpr ha)
      have d2 : τ j₂ ≠ a₂ := fun d => by simpa [B, π, d, z2] using h j₂
      have d3 : τ j₂ ≠ σ j₁ := fun d => n2 (d ▸ ha)
      refine ⟨fun j => ?_, by simp [e, d1, c], fun q => d1 (by rw [← e, q])⟩
      rw [e]
      obtain rfl | x := eq_or_ne j j₁
      · exact m1
      obtain rfl | y := eq_or_ne j j₂
      · simpa [B, π, d2, d3] using h j
      exact hmid j x y
  have hlt : B.permanent < A.permanent := by
    rw [permanent_eq_card_perms hB.1, permanent_eq_card_perms hA.1]
    refine (card_le_card_of_injOn Φ (fun τ hτ => ?_) fun τ hτ τ' hτ' h => ?_).trans_lt
      (card_erase_lt_of_mem hσA)
    · have := key τ (mem_filter.mp hτ).2
      exact mem_erase.mpr ⟨this.2.2, mem_filter.mpr ⟨mem_univ _, this.1⟩⟩
    · have e : τ j₁ = a₂ ↔ τ' j₁ = a₂ := by
        rw [← (key τ (mem_filter.mp hτ).2).2.1, h, (key τ' (mem_filter.mp hτ').2).2.1]
      simp only [Φ, e] at h
      split_ifs at h
      exacts [mul_right_cancel h, h]
  have : minPermanent v k ≤ B.permanent := Nat.sInf_le ⟨B, hB, rfl⟩
  omega

end OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H3

theorem OMA.solution :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H3 :=
  OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H3.min_permanent_pos_and_connected
