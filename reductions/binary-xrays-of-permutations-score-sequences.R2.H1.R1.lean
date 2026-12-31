import OMAReductions.R_binary_xrays_of_permutations_score_sequences_R2

-- Reduction binary-xrays-of-permutations-score-sequences.R2.H1.R1
-- Eliminates slack/free via the exact interval characterization 2 <= slack t <-> p < t < q,
-- proves the shifted-reflection path theorem (closing f u = u unconditionally when u - 1 in M),
-- proves 1-step and 2-step elementary swap chains, and splits into:
--   H1: near-permutation regime (M = {u - 1, u + 1}), reduced directly to binary X-ray existence
--   H2: wide-gap / high-multiplicity regime (p + 3 <= q) with slack eliminated.

namespace OMA.R_binary_xrays_of_permutations_score_sequences_R2_H1_R1

open Finset OMA.R_binary_xrays_of_permutations_score_sequences_R2

-- Case 1: Near-permutation regime (missing set M = {u - 1, u + 1}, multiplicity 3 of u).
-- The goal reduces directly to realizing {f i + i} as a binary X-ray permutation w.
def H1 : Prop :=
  ∀ (n : ℕ) (f : Fin n → Fin n) (u : Fin n),
    0 < u.val → u.val + 1 < n →
    Function.Injective (fun i => (f i).val + i.val) →
    (∀ k, (f k).val + 1 ≠ u.val) →
    (∀ k, (f k).val ≠ u.val + 1) →
    (∀ v : Fin n, v.val + 1 ≠ u.val → v.val ≠ u.val + 1 → ∃ k, f k = v) →
    (∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j) →
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ (f i = u ∧ f j = u)) →
    f u ≠ u →
    (∀ (d : ℤ) (j : Fin n) (r : ℕ) (x : Fin (r + 1) → Fin n),
      0 < r → Function.Injective x →
      (∀ t : Fin r, ((f (x t.castSucc)).val : ℤ) - d = ((x t.succ).val : ℤ)) →
      x (Fin.last r) = j → f j = u → (j.val : ℤ) + d = (u.val : ℤ) →
      (x 0).val + 1 ≠ j.val ∧ (x 0).val ≠ j.val + 1) →
    (∀ x y : Fin n, x ≠ y → (f x).val + x.val = (f y).val + y.val + 1 → ¬ (f x = u ∧ f y = u)) →
    (∀ x₁ y₁ x₂ y₂ : Fin n,
      x₁ ≠ y₁ → x₁ ≠ x₂ → x₁ ≠ y₂ → y₁ ≠ x₂ → y₁ ≠ y₂ → x₂ ≠ y₂ →
      (y₁.val = x₁.val + 1 ∨ (f x₁).val + x₁.val = (f y₁).val + y₁.val + 1) →
      (y₂.val = x₂.val + 1 ∨ (f x₂).val + x₂.val = (f y₂).val + y₂.val + 1) →
      (f x₂).val = (f y₁).val + 1 → ¬ (f x₁ = u ∧ f y₂ = u)) →
    ∃ w ρ : Equiv.Perm (Fin n), ∀ k, (w k).val + k.val = (f (ρ k)).val + (ρ k).val

-- Case 2: Wide-gap / high-multiplicity regime (p + 3 <= q between extremal missing values).
def H2 : Prop :=
  ∀ (n : ℕ) (f : Fin n → Fin n) (p u q : Fin n),
    p.val < u.val → u.val < q.val → p.val + 3 ≤ q.val →
    Function.Injective (fun i => (f i).val + i.val) →
    (∑ i : Fin n, ((f i).val : ℤ)) * 2 = (n : ℤ) * ((n : ℤ) - 1) →
    (∀ k, f k ≠ p) → (∀ k, f k ≠ q) →
    (∀ v : Fin n, v.val < p.val → ∃ k, f k = v) →
    (∀ v : Fin n, q.val < v.val → ∃ k, f k = v) →
    (∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j) →
    (∀ i j : Fin n, j.val = i.val + 1 →
      ¬ (p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val)) →
    (∀ (d : ℤ) (j : Fin n) (r : ℕ) (x : Fin (r + 1) → Fin n),
      0 < r → Function.Injective x →
      (∀ t : Fin r, ((f (x t.castSucc)).val : ℤ) - d = ((x t.succ).val : ℤ)) →
      x (Fin.last r) = j →
      ¬ ((x 0).val + 1 = j.val ∧ (p.val : ℤ) < (j.val : ℤ) + d ∧
          (j.val : ℤ) + d ≤ ((f j).val : ℤ) ∧ (f j).val < q.val) ∧
      ¬ ((x 0).val = j.val + 1 ∧ p.val < (f j).val ∧
          ((f j).val : ℤ) ≤ (j.val : ℤ) + d ∧ (j.val : ℤ) + d < (q.val : ℤ))) →
    (∀ x y : Fin n, x ≠ y → (f x).val + x.val = (f y).val + y.val + 1 →
      ¬ (p.val < (f x).val ∧ (f x).val ≤ (f y).val ∧ (f y).val < q.val)) →
    (∀ x₁ y₁ x₂ y₂ : Fin n,
      x₁ ≠ y₁ → x₁ ≠ x₂ → x₁ ≠ y₂ → y₁ ≠ x₂ → y₁ ≠ y₂ → x₂ ≠ y₂ →
      (y₁.val = x₁.val + 1 ∨ (f x₁).val + x₁.val = (f y₁).val + y₁.val + 1) →
      (y₂.val = x₂.val + 1 ∨ (f x₂).val + x₂.val = (f y₂).val + y₂.val + 1) →
      (f x₂).val = (f y₁).val + 1 →
      ¬ (p.val < (f x₁).val ∧ (f x₁).val ≤ (f y₂).val ∧ (f y₂).val < q.val)) →
    ∃ i j : Fin n, i ≠ j ∧ p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val ∧
      ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ k)).val : ℤ) + ((ρ k).val : ℤ)

lemma sum_fin_val_mul_two (n : ℕ) :
    (∑ v : Fin n, (v.val : ℤ)) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
  have hi := idx_sum (n := n) (k := n) (le_refl n)
  have hu : univ.filter (fun i : Fin n => i.val < n) = univ :=
    filter_true_of_mem fun i _ => i.isLt
  rw [hu] at hi
  exact hi

lemma fiber_card_ne_u {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (v : Fin n) (hvu : v ≠ u) :
    (univ.filter (fun k : Fin n => f k = v)).card =
      if (∀ k : Fin n, f k ≠ v) then 0 else 1 := by
  split_ifs with h
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro k _
    exact h k
  · push Not at h
    obtain ⟨k₀, hk₀⟩ := h
    have heq : univ.filter (fun k : Fin n => f k = v) = {k₀} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hk => hu_uniq v hvu k k₀ hk hk₀, fun hk => hk ▸ hk₀⟩
    rw [heq, card_singleton]

lemma card_fiber_u {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j) :
    (univ.filter (fun k : Fin n => f k = u)).card =
      (univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)).card + 1 := by
  let M := univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)
  have huM : u ∉ M := by
    simp only [M, mem_filter, mem_univ, true_and, not_forall, not_not]
    obtain ⟨i, _, _, hi, _⟩ := hu_rep
    exact ⟨i, hi⟩
  have hpart : (univ : Finset (Fin n)).card =
      ∑ v : Fin n, (univ.filter (fun k : Fin n => f k = v)).card := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  rw [card_univ, Fintype.card_fin, ← add_sum_erase _ _ (mem_univ u)] at hpart
  have hsub : M ⊆ univ.erase u :=
    fun v hv => mem_erase.mpr ⟨fun h => huM (h ▸ hv), mem_univ v⟩
  have hrest : ∑ v ∈ univ.erase u, (univ.filter (fun k : Fin n => f k = v)).card =
      n - 1 - M.card := by
    have h1 : ∑ v ∈ univ.erase u, (univ.filter (fun k : Fin n => f k = v)).card =
        ∑ v ∈ univ.erase u, (if v ∈ M then 0 else 1) := by
      refine sum_congr rfl (fun v hv => ?_)
      have hvu : v ≠ u := (mem_erase.mp hv).1
      rw [fiber_card_ne_u f u hu_uniq v hvu]
      simp [M]
    rw [h1, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
    have hfilt : (univ.erase u).filter (fun v => v ∉ M) = (univ.erase u) \ M := by
      ext v; simp [mem_sdiff]
    rw [hfilt, card_sdiff, inter_eq_left.mpr hsub, card_erase_of_mem (mem_univ u), card_univ,
      Fintype.card_fin]
  have hMle : M.card ≤ n - 1 := by
    have := card_le_card hsub
    rwa [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at this
  have hn : 1 ≤ n := by
    obtain ⟨i, _⟩ := hu_rep
    exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i))
  change (univ.filter (fun k : Fin n => f k = u)).card = M.card + 1
  omega

lemma fiber_card_int_formula {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (v : Fin n) :
    ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) =
      1 - (if v ∈ univ.filter (fun w : Fin n => ∀ k : Fin n, f k ≠ w) then 1 else 0) +
      (if v = u then ((univ.filter (fun w : Fin n => ∀ k : Fin n, f k ≠ w)).card : ℤ) else 0) := by
  let M := univ.filter (fun w : Fin n => ∀ k : Fin n, f k ≠ w)
  change ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) =
    1 - (if v ∈ M then 1 else 0) + (if v = u then (M.card : ℤ) else 0)
  have huM : u ∉ M := by
    simp only [M, mem_filter, mem_univ, true_and, not_forall, not_not]
    obtain ⟨i, _, _, hi, _⟩ := hu_rep
    exact ⟨i, hi⟩
  by_cases hvu : v = u
  · subst hvu
    have hc := card_fiber_u f v hu_rep hu_uniq
    simp only [huM, ↓reduceIte, sub_zero, hc]
    push_cast; ring
  · rw [fiber_card_ne_u f u hu_uniq v hvu]
    simp only [hvu, ↓reduceIte, add_zero, M, mem_filter, mem_univ, true_and]
    split_ifs <;> norm_num

lemma sum_missing_eq {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (hs : (∑ i : Fin n, ((f i).val : ℤ)) * 2 = (n : ℤ) * ((n : ℤ) - 1)) :
    let M := univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)
    ∑ v ∈ M, (v.val : ℤ) = (M.card : ℤ) * (u.val : ℤ) := by
  intro M
  have hfib : ∑ k : Fin n, ((f k).val : ℤ) =
      ∑ v : Fin n, ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) * (v.val : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun v _ => ?_)
    have hcongr : ∑ k ∈ univ.filter (fun k : Fin n => f k = v), ((f k).val : ℤ) =
        ∑ _k ∈ univ.filter (fun k : Fin n => f k = v), (v.val : ℤ) := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [(mem_filter.mp hk).2]
    rw [hcongr, sum_const, nsmul_eq_mul]
  have hexp : ∑ v : Fin n, ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) * (v.val : ℤ) =
      (∑ v : Fin n, (v.val : ℤ)) - (∑ v ∈ M, (v.val : ℤ)) + (M.card : ℤ) * (u.val : ℤ) := by
    have h1 : ∀ v : Fin n,
        ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) * (v.val : ℤ) =
        (v.val : ℤ) - (if v ∈ M then (v.val : ℤ) else 0) +
          (if v = u then (M.card : ℤ) * (u.val : ℤ) else 0) := by
      intro v
      have hfc := fiber_card_int_formula f u hu_rep hu_uniq v
      change ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) =
        1 - (if v ∈ M then 1 else 0) + (if v = u then (M.card : ℤ) else 0) at hfc
      rw [hfc]
      by_cases hm : v ∈ M <;> by_cases hvu : v = u
      · rw [hvu] at hm ⊢; simp [hm]
      · simp [hm, hvu]
      · rw [hvu] at hm ⊢; simp [hm]; ring
      · simp [hm, hvu]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib]
    have hMsum : ∑ v : Fin n, (if v ∈ M then (v.val : ℤ) else 0) = ∑ v ∈ M, (v.val : ℤ) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have husum : ∑ v : Fin n, (if v = u then (M.card : ℤ) * (u.val : ℤ) else 0) =
        (M.card : ℤ) * (u.val : ℤ) := by
      simp
    rw [hMsum, husum]
  have hv2 := sum_fin_val_mul_two n
  linarith

lemma missing_nonempty_lt_gt {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (hs : (∑ i : Fin n, ((f i).val : ℤ)) * 2 = (n : ℤ) * ((n : ℤ) - 1)) :
    let M := univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)
    M.Nonempty ∧ (∃ v ∈ M, v < u) ∧ (∃ v ∈ M, u < v) := by
  intro M
  have huM : u ∉ M := by
    simp only [M, mem_filter, mem_univ, true_and, not_forall, not_not]
    obtain ⟨i, _, _, hi, _⟩ := hu_rep
    exact ⟨i, hi⟩
  have hcu : 2 ≤ (univ.filter (fun k : Fin n => f k = u)).card := by
    obtain ⟨i, j, hij, hi, hj⟩ := hu_rep
    have hsub : ({i, j} : Finset (Fin n)) ⊆ univ.filter (fun k : Fin n => f k = u) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      simp only [mem_filter, mem_univ, true_and]
      rcases hk with rfl | rfl <;> assumption
    calc 2 = ({i, j} : Finset (Fin n)).card := (card_pair hij).symm
      _ ≤ _ := card_le_card hsub
  have hMc : 1 ≤ M.card := by
    have := card_fiber_u f u hu_rep hu_uniq
    change (univ.filter (fun k : Fin n => f k = u)).card = M.card + 1 at this
    omega
  have hMne : M.Nonempty := card_pos.mp (by omega)
  have hsum := sum_missing_eq f u hu_rep hu_uniq hs
  refine ⟨hMne, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hgt : ∀ v ∈ M, ((u.val : ℤ) + 1) ≤ (v.val : ℤ) := by
      intro v hv
      have hle := hno v hv
      have hne : v ≠ u := fun h => huM (h ▸ hv)
      have : u.val < v.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
      omega
    have hle_sum : ∑ _v ∈ M, ((u.val : ℤ) + 1) ≤ ∑ v ∈ M, (v.val : ℤ) :=
      sum_le_sum hgt
    rw [sum_const, nsmul_eq_mul] at hle_sum
    have hMc_pos : (0 : ℤ) < (M.card : ℤ) := by exact_mod_cast (by omega : 0 < M.card)
    nlinarith
  · by_contra hno
    push Not at hno
    have hlt : ∀ v ∈ M, (v.val : ℤ) ≤ ((u.val : ℤ) - 1) := by
      intro v hv
      have hle := hno v hv
      have hne : v ≠ u := fun h => huM (h ▸ hv)
      have : v.val < u.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      omega
    have hle_sum : ∑ v ∈ M, (v.val : ℤ) ≤ ∑ _v ∈ M, ((u.val : ℤ) - 1) :=
      sum_le_sum hlt
    rw [sum_const, nsmul_eq_mul] at hle_sum
    have hMc_pos : (0 : ℤ) < (M.card : ℤ) := by exact_mod_cast (by omega : 0 < M.card)
    nlinarith

lemma slack_succ_diff {n : ℕ} (f : Fin n → Fin n) (t : ℕ) :
    (((t + 1 : ℕ) : ℤ) * (((t + 1 : ℕ) : ℤ) + 1) -
      2 * ∑ k : Fin n, max (((t + 1 : ℕ) : ℤ) - ((f k).val : ℤ)) 0) -
    ((t : ℤ) * ((t : ℤ) + 1) - 2 * ∑ k : Fin n, max ((t : ℤ) - ((f k).val : ℤ)) 0) =
    2 * (((t : ℤ) + 1) - ((univ.filter (fun k : Fin n => (f k).val ≤ t)).card : ℤ)) := by
  have hdiff : ∑ k : Fin n, max (((t + 1 : ℕ) : ℤ) - ((f k).val : ℤ)) 0 -
      ∑ k : Fin n, max ((t : ℤ) - ((f k).val : ℤ)) 0 =
      ((univ.filter (fun k : Fin n => (f k).val ≤ t)).card : ℤ) := by
    rw [← sum_sub_distrib, card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun k _ => ?_)
    push_cast
    split_ifs <;> omega
  push_cast at hdiff ⊢
  linarith

lemma card_f_le_eq {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (t : ℕ) (ht : t < n) :
    let M := univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)
    ((univ.filter (fun k : Fin n => (f k).val ≤ t)).card : ℤ) =
      ((t : ℤ) + 1) - ((M.filter (fun v : Fin n => v.val ≤ t)).card : ℤ) +
        (if u.val ≤ t then (M.card : ℤ) else 0) := by
  intro M
  set S : Finset (Fin n) := univ.filter (fun v : Fin n => v.val ≤ t) with hS
  have hScard : S.card = t + 1 := by
    have heq : S = univ.filter (fun v : Fin n => v.val < t + 1) := by
      ext v
      simp only [hS, mem_filter, mem_univ, true_and]
      omega
    rw [heq, card_filter_lt (by omega)]
  have hpart : (univ.filter (fun k : Fin n => (f k).val ≤ t)).card =
      ∑ v ∈ S, (univ.filter (fun k : Fin n => f k = v)).card := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := S)]
    · refine sum_congr rfl (fun v hv => ?_)
      have hvt : v.val ≤ t := (mem_filter.mp hv).2
      congr 1; ext k
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hvt, h⟩⟩
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
  rw [hpart, Nat.cast_sum]
  have h1 : ∀ v ∈ S, ((univ.filter (fun k : Fin n => f k = v)).card : ℤ) =
      1 - (if v ∈ M then (1 : ℤ) else 0) + (if v = u then (M.card : ℤ) else 0) :=
    fun v _ => fiber_card_int_formula f u hu_rep hu_uniq v
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hScard]
  have hMfilt : ∑ v ∈ S, (if v ∈ M then (1 : ℤ) else 0) =
      ((M.filter (fun v : Fin n => v.val ≤ t)).card : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext v; simp [hS, and_comm]
  have huS : ∑ v ∈ S, (if v = u then (M.card : ℤ) else 0) =
      if u.val ≤ t then (M.card : ℤ) else 0 := by
    by_cases hu : u.val ≤ t
    · have hmem : u ∈ S := mem_filter.mpr ⟨mem_univ _, hu⟩
      rw [sum_ite_eq' S u, if_pos hmem, if_pos hu]
    · have hmem : u ∉ S := fun h => hu (mem_filter.mp h).2
      rw [sum_ite_eq' S u, if_neg hmem, if_neg hu]
  rw [hMfilt, huS]
  push_cast; ring

lemma slack_ge_two_iff {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (hs : (∑ i : Fin n, ((f i).val : ℤ)) * 2 = (n : ℤ) * ((n : ℤ) - 1))
    (p q : Fin n)
    (hpM : ∀ k : Fin n, f k ≠ p)
    (hqM : ∀ k : Fin n, f k ≠ q)
    (hp_min : ∀ v : Fin n, (∀ k : Fin n, f k ≠ v) → p ≤ v)
    (hq_max : ∀ v : Fin n, (∀ k : Fin n, f k ≠ v) → v ≤ q)
    (hpu : p < u) (huq : u < q) :
    ∀ t : ℤ, 0 ≤ t → t < (n : ℤ) →
      (2 ≤ t * (t + 1) - 2 * ∑ k : Fin n, max (t - ((f k).val : ℤ)) 0 ↔
        (p.val : ℤ) < t ∧ t < (q.val : ℤ)) := by
  let M := univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)
  let sl : ℕ → ℤ := fun t =>
    (t : ℤ) * ((t : ℤ) + 1) - 2 * ∑ k : Fin n, max ((t : ℤ) - ((f k).val : ℤ)) 0
  have hsl0 : sl 0 = 0 := by
    simp only [sl, Nat.cast_zero, zero_mul, zero_sub]
    have h0 : ∑ k : Fin n, max (-((f k).val : ℤ)) 0 = 0 := by
      refine sum_eq_zero (fun k _ => ?_)
      exact max_eq_right (by omega)
    rw [h0]; ring
  have hsl_top : sl (n - 1) = 0 := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ u))
    simp only [sl]
    have hmax : ∑ k : Fin n, max (((n - 1 : ℕ) : ℤ) - ((f k).val : ℤ)) 0 =
        ∑ k : Fin n, (((n - 1 : ℕ) : ℤ) - ((f k).val : ℤ)) := by
      refine sum_congr rfl (fun k _ => max_eq_left ?_)
      have hk := (f k).isLt
      omega
    rw [hmax, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hn1]
    linarith
  have hstep_lt : ∀ t : ℕ, t < u.val →
      sl (t + 1) - sl t = 2 * ((M.filter (fun v : Fin n => v.val ≤ t)).card : ℤ) := by
    intro t ht
    have htn : t < n := lt_trans ht u.isLt
    have hd := slack_succ_diff f t
    have hc := card_f_le_eq f u hu_rep hu_uniq t htn
    have hnot : ¬ (u.val ≤ t) := by omega
    simp only [hnot, ↓reduceIte, add_zero] at hc
    change sl (t + 1) - sl t = _ at hd
    linarith
  have hstep_ge : ∀ t : ℕ, u.val ≤ t → t < n →
      sl (t + 1) - sl t = -2 * ((M.filter (fun v : Fin n => t < v.val)).card : ℤ) := by
    intro t htu htn
    have hd := slack_succ_diff f t
    have hc := card_f_le_eq f u hu_rep hu_uniq t htn
    simp only [htu, ↓reduceIte] at hc
    have hsplit : (M.filter (fun v : Fin n => v.val ≤ t)).card +
        (M.filter (fun v : Fin n => t < v.val)).card = M.card := by
      have hdisj : Disjoint (M.filter (fun v : Fin n => v.val ≤ t))
          (M.filter (fun v : Fin n => t < v.val)) := by
        rw [disjoint_left]
        intro v hv1 hv2
        have h1 := (mem_filter.mp hv1).2
        have h2 := (mem_filter.mp hv2).2
        omega
      have hunion : M.filter (fun v : Fin n => v.val ≤ t) ∪
          M.filter (fun v : Fin n => t < v.val) = M := by
        ext v
        simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
        · intro hm
          rcases le_or_gt v.val t with h | h
          · exact Or.inl ⟨hm, h⟩
          · exact Or.inr ⟨hm, h⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    have hsplit_z : ((M.filter (fun v : Fin n => v.val ≤ t)).card : ℤ) +
        ((M.filter (fun v : Fin n => t < v.val)).card : ℤ) = (M.card : ℤ) := by
      exact_mod_cast hsplit
    change sl (t + 1) - sl t = _ at hd
    linarith
  have hsl_le_p : ∀ t : ℕ, t ≤ p.val → sl t = 0 := by
    intro t
    induction t with
    | zero => intro _; exact hsl0
    | succ t ih =>
      intro ht
      have htu : t < u.val := by have := hpu; omega
      have hst := hstep_lt t htu
      have hemp : M.filter (fun v : Fin n => v.val ≤ t) = ∅ := by
        rw [filter_eq_empty_iff]
        intro v hv
        have hle := hp_min v (mem_filter.mp hv).2
        show ¬ (v.val ≤ t)
        have : p.val ≤ v.val := hle
        omega
      rw [hemp, card_empty, Nat.cast_zero, mul_zero] at hst
      have := ih (by omega)
      linarith
  have hsl_p1 : 2 ≤ sl (p.val + 1) := by
    have hst := hstep_lt p.val hpu
    have hmem : p ∈ M.filter (fun v : Fin n => v.val ≤ p.val) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpM⟩, le_rfl⟩
    have hpos : 1 ≤ (M.filter (fun v : Fin n => v.val ≤ p.val)).card :=
      card_pos.mpr ⟨p, hmem⟩
    have hp0 := hsl_le_p p.val le_rfl
    omega
  have hsl_mid_lo : ∀ t : ℕ, p.val < t → t ≤ u.val → 2 ≤ sl t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro hpt htu
      by_cases heq : t = p.val
      · subst heq; exact hsl_p1
      · have hst := hstep_lt t (by omega)
        have hprev := ih (by omega) (by omega)
        have hnn : (0 : ℤ) ≤ ((M.filter (fun v : Fin n => v.val ≤ t)).card : ℤ) :=
          Nat.cast_nonneg _
        linarith
  have hsl_ge_q : ∀ k : ℕ, k ≤ (n - 1) - q.val → sl (n - 1 - k) = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hsl_top
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have htq : q.val ≤ n - 1 - (k + 1) := by omega
      have htu : u.val ≤ n - 1 - (k + 1) := by have := huq; omega
      have htn : n - 1 - (k + 1) < n := by have := q.isLt; omega
      have hst := hstep_ge (n - 1 - (k + 1)) htu htn
      have hsucc : n - 1 - (k + 1) + 1 = n - 1 - k := by have := q.isLt; omega
      rw [hsucc] at hst
      have hemp : M.filter (fun v : Fin n => n - 1 - (k + 1) < v.val) = ∅ := by
        rw [filter_eq_empty_iff]
        intro v hv
        have hle := hq_max v (mem_filter.mp hv).2
        show ¬ (n - 1 - (k + 1) < v.val)
        have : v.val ≤ q.val := hle
        omega
      rw [hemp, card_empty, Nat.cast_zero, mul_zero] at hst
      linarith
  have hsl_q_eq : ∀ t : ℕ, q.val ≤ t → t < n → sl t = 0 := by
    intro t htq htn
    have := hsl_ge_q (n - 1 - t) (by omega)
    have heq : n - 1 - (n - 1 - t) = t := by omega
    rwa [heq] at this
  have hsl_qm1 : 2 ≤ sl (q.val - 1) := by
    have htu : u.val ≤ q.val - 1 := by have := huq; omega
    have htn : q.val - 1 < n := by have := q.isLt; omega
    have hst := hstep_ge (q.val - 1) htu htn
    have hsucc : q.val - 1 + 1 = q.val := by have := huq; omega
    rw [hsucc] at hst
    have hmem : q ∈ M.filter (fun v : Fin n => q.val - 1 < v.val) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hqM⟩, by have := huq; omega⟩
    have hpos : 1 ≤ (M.filter (fun v : Fin n => q.val - 1 < v.val)).card :=
      card_pos.mpr ⟨q, hmem⟩
    have hq0 := hsl_q_eq q.val le_rfl q.isLt
    omega
  have hsl_mid_hi : ∀ k : ℕ, k ≤ (q.val - 1) - u.val → 2 ≤ sl (q.val - 1 - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hsl_qm1
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have htu : u.val ≤ q.val - 1 - (k + 1) := by omega
      have htn : q.val - 1 - (k + 1) < n := by have := q.isLt; omega
      have hst := hstep_ge (q.val - 1 - (k + 1)) htu htn
      have hsucc : q.val - 1 - (k + 1) + 1 = q.val - 1 - k := by have := huq; omega
      rw [hsucc] at hst
      have hnn : (0 : ℤ) ≤ ((M.filter (fun v : Fin n => q.val - 1 - (k + 1) < v.val)).card : ℤ) :=
        Nat.cast_nonneg _
      linarith
  intro t ht0 htn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hmn : m < n := by exact_mod_cast htn
  change 2 ≤ sl m ↔ _
  constructor
  · intro h2
    by_contra hnot
    have hcases : m ≤ p.val ∨ q.val ≤ m := by omega
    rcases hcases with hle | hge
    · have := hsl_le_p m hle; omega
    · have := hsl_q_eq m hge hmn; omega
  · rintro ⟨hpm, hmq⟩
    have hpm' : p.val < m := by exact_mod_cast hpm
    have hmq' : m < q.val := by exact_mod_cast hmq
    by_cases hmu : m ≤ u.val
    · exact hsl_mid_lo m hpm' hmu
    · have := hsl_mid_hi (q.val - 1 - m) (by omega)
      have heq : q.val - 1 - (q.val - 1 - m) = m := by omega
      rwa [heq] at this

lemma exists_cycle_perm {n m : ℕ} (hm : 0 < m) (x : Fin m → Fin n)
    (hx : Function.Injective x) :
    ∃ c : Equiv.Perm (Fin n),
      (∀ t : Fin m, c (x t) = x ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩) ∧
      (∀ k : Fin n, (∀ t : Fin m, x t ≠ k) → c k = k) := by
  classical
  let fwd : Fin n → Fin n := fun k =>
    if h : ∃ t : Fin m, x t = k then
      x ⟨(h.choose.val + 1) % m, Nat.mod_lt _ hm⟩
    else k
  let bwd : Fin n → Fin n := fun k =>
    if h : ∃ t : Fin m, x t = k then
      x ⟨(h.choose.val + m - 1) % m, Nat.mod_lt _ hm⟩
    else k
  have hfwd_x : ∀ t : Fin m, fwd (x t) = x ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩ := by
    intro t
    have hex : ∃ s : Fin m, x s = x t := ⟨t, rfl⟩
    simp only [fwd, dif_pos hex]
    have hch : hex.choose = t := hx hex.choose_spec
    rw [hch]
  have hbwd_x : ∀ t : Fin m, bwd (x t) = x ⟨(t.val + m - 1) % m, Nat.mod_lt _ hm⟩ := by
    intro t
    have hex : ∃ s : Fin m, x s = x t := ⟨t, rfl⟩
    simp only [bwd, dif_pos hex]
    have hch : hex.choose = t := hx hex.choose_spec
    rw [hch]
  have hfwd_out : ∀ k : Fin n, (∀ t : Fin m, x t ≠ k) → fwd k = k := by
    intro k hk
    have hnex : ¬ ∃ t : Fin m, x t = k := fun ⟨t, ht⟩ => hk t ht
    simp only [fwd, dif_neg hnex]
  have hbwd_out : ∀ k : Fin n, (∀ t : Fin m, x t ≠ k) → bwd k = k := by
    intro k hk
    have hnex : ¬ ∃ t : Fin m, x t = k := fun ⟨t, ht⟩ => hk t ht
    simp only [bwd, dif_neg hnex]
  have hleft : Function.LeftInverse bwd fwd := by
    intro k
    by_cases hex : ∃ t : Fin m, x t = k
    · obtain ⟨t, rfl⟩ := hex
      rw [hfwd_x, hbwd_x]
      congr 1; ext
      change ((t.val + 1) % m + m - 1) % m = t.val
      have ht := t.isLt
      by_cases hlast : t.val + 1 = m
      · rw [hlast, Nat.mod_self, zero_add]
        have : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have hlt : t.val + 1 < m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : t.val + 1 + m - 1 = t.val + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hk : ∀ t : Fin m, x t ≠ k := fun t ht => hex ⟨t, ht⟩
      rw [hfwd_out k hk, hbwd_out k hk]
  have hright : Function.RightInverse bwd fwd := by
    intro k
    by_cases hex : ∃ t : Fin m, x t = k
    · obtain ⟨t, rfl⟩ := hex
      rw [hbwd_x, hfwd_x]
      congr 1; ext
      change ((t.val + m - 1) % m + 1) % m = t.val
      have ht := t.isLt
      by_cases h0 : t.val = 0
      · rw [h0, zero_add]
        have hlt : m - 1 < m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : m - 1 + 1 = m := by omega
        rw [h1, Nat.mod_self]
      · have hge : t.val + m - 1 = (t.val - 1) + m := by omega
        have hlt : t.val - 1 < m := by omega
        have hmod : (t.val + m - 1) % m = t.val - 1 := by
          rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have h1 : t.val - 1 + 1 = t.val := by omega
        rw [hmod, h1, Nat.mod_eq_of_lt ht]
    · have hk : ∀ t : Fin m, x t ≠ k := fun t ht => hex ⟨t, ht⟩
      rw [hbwd_out k hk, hfwd_out k hk]
  exact ⟨⟨fwd, bwd, hleft, hright⟩, hfwd_x, hfwd_out⟩

lemma shifted_reflection_left {n : ℕ} (f : Fin n → Fin n) (p q : Fin n)
    (d : ℤ) (j : Fin n) (r : ℕ) (hr : 0 < r) (x : Fin (r + 1) → Fin n)
    (hx_inj : Function.Injective x)
    (hx_step : ∀ t : Fin r, ((f (x t.castSucc)).val : ℤ) - d = ((x t.succ).val : ℤ))
    (hx_end : x (Fin.last r) = j)
    (hx_start : (x 0).val + 1 = j.val)
    (hlo : (p.val : ℤ) < (j.val : ℤ) + d)
    (hmid : (j.val : ℤ) + d ≤ ((f j).val : ℤ))
    (hhi : (f j).val < q.val) :
    ∃ i j' : Fin n, i ≠ j' ∧ p.val < (f i).val ∧ (f i).val ≤ (f j').val ∧ (f j').val < q.val ∧
      ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j' then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ k)).val : ℤ) + ((ρ k).val : ℤ) := by
  let last_idx : Fin r := ⟨r - 1, by omega⟩
  let i : Fin n := x last_idx.castSucc
  have hfi : ((f i).val : ℤ) = (j.val : ℤ) + d := by
    have hst := hx_step last_idx
    have hsucc : last_idx.succ = Fin.last r := by ext; simp [last_idx]; omega
    rw [hsucc, hx_end] at hst
    linarith
  have hij : i ≠ j := by
    intro h
    rw [← hx_end] at h
    have := hx_inj h
    have hv : last_idx.castSucc.val = (Fin.last r).val := congrArg Fin.val this
    simp [last_idx] at hv
    omega
  obtain ⟨c₁, hc₁_in, hc₁_out⟩ := exists_cycle_perm (Nat.succ_pos r) x hx_inj
  have hx_sub_inj : Function.Injective (fun t : Fin r => x t.castSucc) :=
    fun a b h => Fin.castSucc_injective r (hx_inj h)
  obtain ⟨ρ, hρ_in, hρ_out⟩ := exists_cycle_perm hr (fun t : Fin r => x t.castSucc) hx_sub_inj
  refine ⟨i, j, hij, by omega, by omega, hhi, ρ.trans c₁, ρ, ?_⟩
  intro k
  by_cases hex : ∃ t : Fin (r + 1), x t = k
  · obtain ⟨t, rfl⟩ := hex
    by_cases htl : t = Fin.last r
    · subst htl
      have hnot_sub : ∀ s : Fin r, x s.castSucc ≠ x (Fin.last r) := by
        intro s hs
        have := congrArg Fin.val (hx_inj hs)
        simp at this; omega
      have hρj : ρ (x (Fin.last r)) = x (Fin.last r) := hρ_out _ hnot_sub
      have hc1j : c₁ (x (Fin.last r)) = x 0 := by
        rw [hc₁_in (Fin.last r)]
        congr 1; ext; simp
      have hne_i : x (Fin.last r) ≠ i := by rw [hx_end]; exact hij.symm
      rw [Equiv.trans_apply, hρj, hc1j]
      simp only [hx_end, hij.symm, ↓reduceIte, sub_zero]
      omega
    · have htr : t.val < r := by
        have := t.isLt
        have : t.val ≠ r := fun h => htl (Fin.ext h)
        omega
      let t' : Fin r := ⟨t.val, htr⟩
      have htt' : t = t'.castSucc := by ext; rfl
      rw [htt']
      have hne_j : x t'.castSucc ≠ j := by
        rw [← hx_end]
        intro h; exact htl (htt'.symm ▸ hx_inj h)
      by_cases hlast : t' = last_idx
      · rw [hlast]
        have hρi : ρ (x last_idx.castSucc) = x 0 := by
          have := hρ_in last_idx
          have hmod : (last_idx.val + 1) % r = 0 := by
            simp only [last_idx]
            have : r - 1 + 1 = r := by omega
            rw [this, Nat.mod_self]
          rw [this]; congr 1; ext; simpa using hmod
        have hc10 : c₁ (x 0) = x ⟨1, by omega⟩ := by
          rw [hc₁_in 0]
          congr 1; ext
          simp only [Fin.val_zero, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hst0 := hx_step ⟨0, hr⟩
        have h0c : (⟨0, hr⟩ : Fin r).castSucc = 0 := by ext; rfl
        have h0s : (⟨0, hr⟩ : Fin r).succ = ⟨1, by omega⟩ := by ext; rfl
        rw [h0c, h0s] at hst0
        have hne_j' : x last_idx.castSucc ≠ j := hlast ▸ hne_j
        rw [Equiv.trans_apply, hρi, hc10]
        simp only [i, hne_j', ↓reduceIte, add_zero]
        have hfi' : ((f (x last_idx.castSucc)).val : ℤ) = (j.val : ℤ) + d := hfi
        omega
      · have hne_i : x t'.castSucc ≠ i := fun h => hlast (Fin.castSucc_injective r (hx_inj h))
        have ht'lt : t'.val < r := t'.isLt
        have ht1 : t'.val + 1 < r := by
          have : t'.val ≠ r - 1 := fun h => hlast (Fin.ext h)
          omega
        have hρt : ρ (x t'.castSucc) = x ⟨t'.val + 1, by omega⟩ := by
          rw [hρ_in t']
          congr 1; ext
          simp only [Fin.val_castSucc]
          exact Nat.mod_eq_of_lt ht1
        have hc1t : c₁ (x ⟨t'.val + 1, by omega⟩) = x ⟨t'.val + 2, by omega⟩ := by
          rw [hc₁_in ⟨t'.val + 1, by omega⟩]
          congr 1; ext
          change (t'.val + 1 + 1) % (r + 1) = t'.val + 2
          exact Nat.mod_eq_of_lt (by omega)
        have hst1 := hx_step t'
        have hst2 := hx_step ⟨t'.val + 1, ht1⟩
        have hs1 : t'.succ = ⟨t'.val + 1, by omega⟩ := by ext; rfl
        have hs2c : (⟨t'.val + 1, ht1⟩ : Fin r).castSucc = ⟨t'.val + 1, by omega⟩ := by ext; rfl
        have hs2s : (⟨t'.val + 1, ht1⟩ : Fin r).succ = ⟨t'.val + 2, by omega⟩ := by ext; rfl
        rw [hs1] at hst1
        rw [hs2c, hs2s] at hst2
        rw [Equiv.trans_apply, hρt, hc1t]
        simp only [hne_i, hne_j, ↓reduceIte, sub_zero, add_zero]
        linarith
  · have hnk : ∀ t : Fin (r + 1), x t ≠ k := fun t ht => hex ⟨t, ht⟩
    have hρk : ρ k = k := hρ_out k (fun t => hnk t.castSucc)
    have hc1k : c₁ k = k := hc₁_out k hnk
    have hne_i : k ≠ i := Ne.symm (hnk last_idx.castSucc)
    have hne_j : k ≠ j := by rw [← hx_end]; exact Ne.symm (hnk (Fin.last r))
    rw [Equiv.trans_apply, hρk, hc1k]
    simp only [hne_i, hne_j, ↓reduceIte, sub_zero, add_zero]

lemma shifted_reflection_right {n : ℕ} (f : Fin n → Fin n) (p q : Fin n)
    (d : ℤ) (j : Fin n) (r : ℕ) (hr : 0 < r) (x : Fin (r + 1) → Fin n)
    (hx_inj : Function.Injective x)
    (hx_step : ∀ t : Fin r, ((f (x t.castSucc)).val : ℤ) - d = ((x t.succ).val : ℤ))
    (hx_end : x (Fin.last r) = j)
    (hx_start : (x 0).val = j.val + 1)
    (hlo : p.val < (f j).val)
    (hmid : ((f j).val : ℤ) ≤ (j.val : ℤ) + d)
    (hhi : (j.val : ℤ) + d < (q.val : ℤ)) :
    ∃ i j' : Fin n, i ≠ j' ∧ p.val < (f i).val ∧ (f i).val ≤ (f j').val ∧ (f j').val < q.val ∧
      ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j' then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ k)).val : ℤ) + ((ρ k).val : ℤ) := by
  let last_idx : Fin r := ⟨r - 1, by omega⟩
  let j' : Fin n := x last_idx.castSucc
  have hfj' : ((f j').val : ℤ) = (j.val : ℤ) + d := by
    have hst := hx_step last_idx
    have hsucc : last_idx.succ = Fin.last r := by ext; simp [last_idx]; omega
    rw [hsucc, hx_end] at hst
    linarith
  have hjj' : j ≠ j' := by
    intro h
    rw [← hx_end] at h
    have := hx_inj h
    have hv : (Fin.last r).val = last_idx.castSucc.val := congrArg Fin.val this
    simp [last_idx] at hv
    omega
  obtain ⟨c₁, hc₁_in, hc₁_out⟩ := exists_cycle_perm (Nat.succ_pos r) x hx_inj
  have hx_sub_inj : Function.Injective (fun t : Fin r => x t.castSucc) :=
    fun a b h => Fin.castSucc_injective r (hx_inj h)
  obtain ⟨ρ, hρ_in, hρ_out⟩ := exists_cycle_perm hr (fun t : Fin r => x t.castSucc) hx_sub_inj
  refine ⟨j, j', hjj', hlo, by omega, by omega, ρ.trans c₁, ρ, ?_⟩
  intro k
  by_cases hex : ∃ t : Fin (r + 1), x t = k
  · obtain ⟨t, rfl⟩ := hex
    by_cases htl : t = Fin.last r
    · subst htl
      have hnot_sub : ∀ s : Fin r, x s.castSucc ≠ x (Fin.last r) := by
        intro s hs
        have := congrArg Fin.val (hx_inj hs)
        simp at this; omega
      have hρj : ρ (x (Fin.last r)) = x (Fin.last r) := hρ_out _ hnot_sub
      have hc1j : c₁ (x (Fin.last r)) = x 0 := by
        rw [hc₁_in (Fin.last r)]
        congr 1; ext; simp
      rw [Equiv.trans_apply, hρj, hc1j]
      simp only [hx_end, hjj', ↓reduceIte, add_zero]
      omega
    · have htr : t.val < r := by
        have := t.isLt
        have : t.val ≠ r := fun h => htl (Fin.ext h)
        omega
      let t' : Fin r := ⟨t.val, htr⟩
      have htt' : t = t'.castSucc := by ext; rfl
      rw [htt']
      have hne_j : x t'.castSucc ≠ j := by
        rw [← hx_end]
        intro h; exact htl (htt'.symm ▸ hx_inj h)
      by_cases hlast : t' = last_idx
      · rw [hlast]
        have hρi : ρ (x last_idx.castSucc) = x 0 := by
          have := hρ_in last_idx
          have hmod : (last_idx.val + 1) % r = 0 := by
            simp only [last_idx]
            have : r - 1 + 1 = r := by omega
            rw [this, Nat.mod_self]
          rw [this]; congr 1; ext; simpa using hmod
        have hc10 : c₁ (x 0) = x ⟨1, by omega⟩ := by
          rw [hc₁_in 0]
          congr 1; ext
          simp only [Fin.val_zero, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hst0 := hx_step ⟨0, hr⟩
        have h0c : (⟨0, hr⟩ : Fin r).castSucc = 0 := by ext; rfl
        have h0s : (⟨0, hr⟩ : Fin r).succ = ⟨1, by omega⟩ := by ext; rfl
        rw [h0c, h0s] at hst0
        have hne_j' : x last_idx.castSucc ≠ j := hlast ▸ hne_j
        rw [Equiv.trans_apply, hρi, hc10]
        simp only [j', hne_j', ↓reduceIte, sub_zero]
        have hfj'' : ((f (x last_idx.castSucc)).val : ℤ) = (j.val : ℤ) + d := hfj'
        omega
      · have hne_j' : x t'.castSucc ≠ j' := fun h => hlast (Fin.castSucc_injective r (hx_inj h))
        have ht'lt : t'.val < r := t'.isLt
        have ht1 : t'.val + 1 < r := by
          have : t'.val ≠ r - 1 := fun h => hlast (Fin.ext h)
          omega
        have hρt : ρ (x t'.castSucc) = x ⟨t'.val + 1, by omega⟩ := by
          rw [hρ_in t']
          congr 1; ext
          simp only [Fin.val_castSucc]
          exact Nat.mod_eq_of_lt ht1
        have hc1t : c₁ (x ⟨t'.val + 1, by omega⟩) = x ⟨t'.val + 2, by omega⟩ := by
          rw [hc₁_in ⟨t'.val + 1, by omega⟩]
          congr 1; ext
          change (t'.val + 1 + 1) % (r + 1) = t'.val + 2
          exact Nat.mod_eq_of_lt (by omega)
        have hst1 := hx_step t'
        have hst2 := hx_step ⟨t'.val + 1, ht1⟩
        have hs1 : t'.succ = ⟨t'.val + 1, by omega⟩ := by ext; rfl
        have hs2c : (⟨t'.val + 1, ht1⟩ : Fin r).castSucc = ⟨t'.val + 1, by omega⟩ := by ext; rfl
        have hs2s : (⟨t'.val + 1, ht1⟩ : Fin r).succ = ⟨t'.val + 2, by omega⟩ := by ext; rfl
        rw [hs1] at hst1
        rw [hs2c, hs2s] at hst2
        rw [Equiv.trans_apply, hρt, hc1t]
        simp only [hne_j, hne_j', ↓reduceIte, sub_zero, add_zero]
        linarith
  · have hnk : ∀ t : Fin (r + 1), x t ≠ k := fun t ht => hex ⟨t, ht⟩
    have hρk : ρ k = k := hρ_out k (fun t => hnk t.castSucc)
    have hc1k : c₁ k = k := hc₁_out k hnk
    have hne_j : k ≠ j := by rw [← hx_end]; exact Ne.symm (hnk (Fin.last r))
    have hne_j' : k ≠ j' := Ne.symm (hnk last_idx.castSucc)
    rw [Equiv.trans_apply, hρk, hc1k]
    simp only [hne_j, hne_j', ↓reduceIte, sub_zero, add_zero]

lemma missing_reaches_u {n : ℕ} (f : Fin n → Fin n) (u v : Fin n)
    (hu_uniq : ∀ w : Fin n, w ≠ u → ∀ i j : Fin n, f i = w → f j = w → i = j)
    (hv_miss : ∀ k : Fin n, f k ≠ v)
    (hvu : v ≠ u) :
    ∃ (r : ℕ) (x : Fin (r + 1) → Fin n),
      0 < r ∧ Function.Injective x ∧
      (∀ t : Fin r, f (x t.castSucc) = x t.succ) ∧
      x 0 = v ∧ x (Fin.last r) = u := by
  classical
  have hex_rep : ∃ b : ℕ, ∃ a < b, f^[a] v = f^[b] v := by
    have hnot_inj : ¬ Function.Injective (fun t : Fin (n + 1) => f^[t.val] v) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨t₁, t₂, heq, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨t₂.val, t₁.val, hlt, heq⟩
    · exact ⟨t₁.val, t₂.val, hgt, heq.symm⟩
  let b := Nat.find hex_rep
  obtain ⟨a, hab, heq⟩ := Nat.find_spec hex_rep
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha' : a = 0 := by omega
    subst ha'
    have hstep : f (f^[b - 1] v) = v := by
      have : f^[b] v = f (f^[b - 1] v) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, Function.iterate_succ_apply']
      rw [← this, ← heq]; rfl
    exact hv_miss (f^[b - 1] v) hstep
  have hne_prev : f^[a - 1] v ≠ f^[b - 1] v := by
    intro hprev
    exact Nat.find_min hex_rep (by omega : b - 1 < b) ⟨a - 1, by omega, hprev⟩
  have hf_eq : f (f^[a - 1] v) = f (f^[b - 1] v) := by
    have h1 : f (f^[a - 1] v) = f^[a] v := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, Function.iterate_succ_apply']
    have h2 : f (f^[b - 1] v) = f^[b] v := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, Function.iterate_succ_apply']
    rw [h1, h2, heq]
  have hau : f^[a] v = u := by
    by_contra hne
    have h1 : f (f^[a - 1] v) = f^[a] v := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, Function.iterate_succ_apply']
    exact hne_prev (hu_uniq (f^[a] v) hne _ _ h1 (hf_eq.symm.trans h1))
  have hex_u : ∃ r : ℕ, f^[r] v = u := ⟨a, hau⟩
  let r := Nat.find hex_u
  have hr_eq : f^[r] v = u := Nat.find_spec hex_u
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr'] at hr_eq
    exact hvu hr_eq
  refine ⟨r, fun t => f^[t.val] v, hr_pos, ?_, ?_, rfl, hr_eq⟩
  · intro t₁ t₂ ht
    dsimp only at ht
    by_contra hne
    have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hpair : ∀ (s₁ s₂ : Fin (r + 1)), s₁.val < s₂.val → f^[s₁.val] v = f^[s₂.val] v → False := by
      intro s₁ s₂ hlt hst
      have hex' : ∃ b' : ℕ, ∃ a' < b', f^[a'] v = f^[b'] v := ⟨s₂.val, s₁.val, hlt, hst⟩
      let b' := Nat.find hex'
      obtain ⟨a', ha'b', ha'eq⟩ := Nat.find_spec hex'
      have hb'_le : b' ≤ s₂.val := Nat.find_min' hex' ⟨s₁.val, hlt, hst⟩
      have ha'_pos : 0 < a' := by
        by_contra h0
        have h0' : a' = 0 := by omega
        subst h0'
        have hstep : f (f^[b' - 1] v) = v := by
          have h1 : f (f^[b' - 1] v) = f^[b'] v := by
            conv_rhs => rw [show b' = (b' - 1) + 1 by omega, Function.iterate_succ_apply']
          rw [h1, ← ha'eq]; rfl
        exact hv_miss _ hstep
      have hprev_ne : f^[a' - 1] v ≠ f^[b' - 1] v := by
        intro hp
        exact Nat.find_min hex' (by omega : b' - 1 < b') ⟨a' - 1, by omega, hp⟩
      have hf_eq' : f (f^[a' - 1] v) = f (f^[b' - 1] v) := by
        have h1 : f (f^[a' - 1] v) = f^[a'] v := by
          conv_rhs => rw [show a' = (a' - 1) + 1 by omega, Function.iterate_succ_apply']
        have h2 : f (f^[b' - 1] v) = f^[b'] v := by
          conv_rhs => rw [show b' = (b' - 1) + 1 by omega, Function.iterate_succ_apply']
        rw [h1, h2, ha'eq]
      have ha'u : f^[a'] v = u := by
        by_contra hne'
        have h1 : f (f^[a' - 1] v) = f^[a'] v := by
          conv_rhs => rw [show a' = (a' - 1) + 1 by omega, Function.iterate_succ_apply']
        exact hprev_ne (hu_uniq (f^[a'] v) hne' _ _ h1 (hf_eq'.symm.trans h1))
      have ha'_lt_r : a' < r := by
        have := s₂.isLt
        omega
      exact Nat.find_min hex_u ha'_lt_r ha'u
    rcases hlt_or with hlt | hgt
    · exact hpair t₁ t₂ hlt ht
    · exact hpair t₂ t₁ hgt ht.symm
  · intro t
    show f (f^[t.val] v) = f^[t.val + 1] v
    rw [Function.iterate_succ_apply']

lemma elem_swap_one {n : ℕ} (f : Fin n → Fin n) (p q : Fin n)
    (x y : Fin n) (hxy : x ≠ y)
    (hs : (f x).val + x.val = (f y).val + y.val + 1)
    (hlo : p.val < (f x).val) (hmid : (f x).val ≤ (f y).val) (hhi : (f y).val < q.val) :
    ∃ i j : Fin n, i ≠ j ∧ p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val ∧
      ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ k)).val : ℤ) + ((ρ k).val : ℤ) := by
  refine ⟨x, y, hxy, hlo, hmid, hhi, Equiv.refl _, Equiv.swap x y, ?_⟩
  intro k
  by_cases hkx : k = x
  · rw [hkx]; simp [hxy]; omega
  by_cases hky : k = y
  · rw [hky]; simp [hxy.symm]; omega
  simp [Equiv.swap_apply_def, hkx, hky]

lemma elem_transfer_pair {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) (_hxy : x ≠ y)
    (htr : y.val = x.val + 1 ∨ (f x).val + x.val = (f y).val + y.val + 1) :
    ∃ π ρ : Equiv.Perm (Fin n),
      (∀ k, k ≠ x → k ≠ y → π k = k ∧ ρ k = k) ∧
      ((f x).val : ℤ) - 1 + ((π x).val : ℤ) = ((f (ρ x)).val : ℤ) + ((ρ x).val : ℤ) ∧
      ((f y).val : ℤ) + 1 + ((π y).val : ℤ) = ((f (ρ y)).val : ℤ) + ((ρ y).val : ℤ) := by
  rcases htr with hadj | hconsec
  · refine ⟨Equiv.swap x y, Equiv.refl _, ?_, ?_, ?_⟩
    · intro k hkx hky; simp [Equiv.swap_apply_def, hkx, hky]
    · simp; omega
    · simp; omega
  · refine ⟨Equiv.refl _, Equiv.swap x y, ?_, ?_, ?_⟩
    · intro k hkx hky; simp [Equiv.swap_apply_def, hkx, hky]
    · simp; omega
    · simp; omega

lemma elem_swap_two {n : ℕ} (f : Fin n → Fin n) (p q : Fin n)
    (x₁ y₁ x₂ y₂ : Fin n)
    (h12 : x₁ ≠ y₁) (h13 : x₁ ≠ x₂) (h14 : x₁ ≠ y₂)
    (h23 : y₁ ≠ x₂) (h24 : y₁ ≠ y₂) (h34 : x₂ ≠ y₂)
    (htr₁ : y₁.val = x₁.val + 1 ∨ (f x₁).val + x₁.val = (f y₁).val + y₁.val + 1)
    (htr₂ : y₂.val = x₂.val + 1 ∨ (f x₂).val + x₂.val = (f y₂).val + y₂.val + 1)
    (hlink : (f x₂).val = (f y₁).val + 1)
    (hlo : p.val < (f x₁).val) (hmid : (f x₁).val ≤ (f y₂).val) (hhi : (f y₂).val < q.val) :
    ∃ i j : Fin n, i ≠ j ∧ p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val ∧
      ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ k)).val : ℤ) + ((ρ k).val : ℤ) := by
  obtain ⟨π₁, ρ₁, hfix₁, hx₁, hy₁⟩ := elem_transfer_pair f x₁ y₁ h12 htr₁
  obtain ⟨π₂, ρ₂, hfix₂, hx₂, hy₂⟩ := elem_transfer_pair f x₂ y₂ h34 htr₂
  have hmem₁ : ∀ z, z ∈ ({x₁, y₁} : Finset (Fin n)) →
      π₁ z ∈ ({x₁, y₁} : Finset (Fin n)) ∧ ρ₁ z ∈ ({x₁, y₁} : Finset (Fin n)) := by
    intro z hz
    constructor <;> by_contra hnot
    · have hne1 : π₁ z ≠ x₁ := fun h => hnot (by simp [h])
      have hne2 : π₁ z ≠ y₁ := fun h => hnot (by simp [h])
      have := (hfix₁ (π₁ z) hne1 hne2).1
      have hze : π₁ z = z := π₁.injective this
      exact hnot (hze.symm ▸ hz)
    · have hne1 : ρ₁ z ≠ x₁ := fun h => hnot (by simp [h])
      have hne2 : ρ₁ z ≠ y₁ := fun h => hnot (by simp [h])
      have := (hfix₁ (ρ₁ z) hne1 hne2).2
      have hze : ρ₁ z = z := ρ₁.injective this
      exact hnot (hze.symm ▸ hz)
  have hdisj₁ : ∀ z, z ∈ ({x₁, y₁} : Finset (Fin n)) →
      π₂ (π₁ z) = π₁ z ∧ ρ₂ (ρ₁ z) = ρ₁ z := by
    intro z hz
    obtain ⟨hp1, hr1⟩ := hmem₁ z hz
    simp only [mem_insert, mem_singleton] at hp1 hr1
    constructor
    · rcases hp1 with h | h <;> rw [h]
      · exact (hfix₂ x₁ h13 h14).1
      · exact (hfix₂ y₁ h23 h24).1
    · rcases hr1 with h | h <;> rw [h]
      · exact (hfix₂ x₁ h13 h14).2
      · exact (hfix₂ y₁ h23 h24).2
  let τ : Equiv.Perm (Fin n) := Equiv.swap y₁ x₂
  refine ⟨x₁, y₂, h14, hlo, hmid, hhi, τ.trans (π₁.trans π₂), τ.trans (ρ₁.trans ρ₂), ?_⟩
  intro k
  by_cases hk1 : k = x₁
  · rw [hk1]
    have hτ : τ x₁ = x₁ := Equiv.swap_apply_of_ne_of_ne h12 h13
    have hd := hdisj₁ x₁ (by simp)
    simp only [Equiv.trans_apply, hτ, hd.1, hd.2, h14, ↓reduceIte, add_zero]
    exact hx₁
  by_cases hk2 : k = x₂
  · rw [hk2]
    have hτ : τ x₂ = y₁ := Equiv.swap_apply_right y₁ x₂
    have hd := hdisj₁ y₁ (by simp)
    simp only [Equiv.trans_apply, hτ, hd.1, hd.2, h13.symm, h34, ↓reduceIte, sub_zero, add_zero]
    omega
  by_cases hk3 : k = y₁
  · rw [hk3]
    have hτ : τ y₁ = x₂ := Equiv.swap_apply_left y₁ x₂
    have hf1 : π₁ x₂ = x₂ ∧ ρ₁ x₂ = x₂ := hfix₁ x₂ h13.symm h23.symm
    simp only [Equiv.trans_apply, hτ, hf1.1, hf1.2, h12.symm, h24, ↓reduceIte, sub_zero, add_zero]
    omega
  by_cases hk4 : k = y₂
  · rw [hk4]
    have hτ : τ y₂ = y₂ := Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm
    have hf1 : π₁ y₂ = y₂ ∧ ρ₁ y₂ = y₂ := hfix₁ y₂ h14.symm h24.symm
    simp only [Equiv.trans_apply, hτ, hf1.1, hf1.2, h14.symm, ↓reduceIte, sub_zero]
    exact hy₂
  · have hτ : τ k = k := Equiv.swap_apply_of_ne_of_ne hk3 hk2
    have hf1 := hfix₁ k hk1 hk3
    have hf2 := hfix₂ k hk2 hk4
    simp only [Equiv.trans_apply, hτ, hf1.1, hf1.2, hf2.1, hf2.2, hk1, hk4, ↓reduceIte,
      sub_zero, add_zero]

lemma near_perm_finish {n : ℕ} (f : Fin n → Fin n) (p u q : Fin n)
    (hpu : p.val + 1 = u.val) (huq : q.val = u.val + 1)
    (hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u)
    (hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j)
    (hpM : ∀ k : Fin n, f k ≠ p) (hqM : ∀ k : Fin n, f k ≠ q)
    (hM_only : ∀ v : Fin n, v ≠ p → v ≠ q → ∃ k : Fin n, f k = v)
    (w ρ : Equiv.Perm (Fin n))
    (hw : ∀ k : Fin n, (w k).val + k.val = (f (ρ k)).val + (ρ k).val) :
    ∃ i j : Fin n, i ≠ j ∧ p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val ∧
      ∃ π ρ' : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ' k)).val : ℤ) + ((ρ' k).val : ℤ) := by
  obtain ⟨i, j, hij, hfi, hfj⟩ := hu_rep
  have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; omega
  have hM_eq : univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v) = {p, q} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hv
      by_contra hnot
      push Not at hnot
      obtain ⟨k, hk⟩ := hM_only v hnot.1 hnot.2
      exact hv k hk
    · rintro (rfl | rfl)
      · exact hpM
      · exact hqM
  have hcu3 : (univ.filter (fun k : Fin n => f k = u)).card = 3 := by
    have hc := card_fiber_u f u ⟨i, j, hij, hfi, hfj⟩ hu_uniq
    rw [hM_eq, card_pair hpq] at hc
    exact hc
  let g : Fin n → Fin n := fun k => if k = i then p else if k = j then q else f k
  have hg_inj : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    by_cases hai : a = i
    · rw [hai] at hab ⊢
      simp only [↓reduceIte] at hab
      by_cases hbi : b = i
      · exact hbi.symm
      by_cases hbj : b = j
      · simp only [hbj, hij.symm, ↓reduceIte] at hab; exact absurd hab hpq
      · simp only [hbi, hbj, ↓reduceIte] at hab; exact absurd hab.symm (hpM b)
    by_cases haj : a = j
    · rw [haj] at hab ⊢
      simp only [hij.symm, ↓reduceIte] at hab
      by_cases hbi : b = i
      · simp only [hbi, ↓reduceIte] at hab; exact absurd hab hpq.symm
      by_cases hbj : b = j
      · exact hbj.symm
      · simp only [hbi, hbj, ↓reduceIte] at hab; exact absurd hab.symm (hqM b)
    · simp only [hai, haj, ↓reduceIte] at hab
      by_cases hbi : b = i
      · simp only [hbi, ↓reduceIte] at hab; exact absurd hab (hpM a)
      by_cases hbj : b = j
      · simp only [hbj, hij.symm, ↓reduceIte] at hab; exact absurd hab (hqM a)
      · simp only [hbi, hbj, ↓reduceIte] at hab
        by_cases hfa : f a = u
        · by_contra hne
          have hsub : ({i, j, a, b} : Finset (Fin n)) ⊆ univ.filter (fun k : Fin n => f k = u) := by
            intro k hk
            simp only [mem_insert, mem_singleton] at hk
            simp only [mem_filter, mem_univ, true_and]
            rcases hk with rfl | rfl | rfl | rfl
            · exact hfi
            · exact hfj
            · exact hfa
            · exact hab.symm.trans hfa
          have hcard4 : ({i, j, a, b} : Finset (Fin n)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hne]
            · simp [Ne.symm haj, Ne.symm hbj]
            · simp [hij, Ne.symm hai, Ne.symm hbi]
          have hle := card_le_card hsub
          omega
        · exact hu_uniq (f a) hfa a b rfl hab.symm
  let ge : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨hg_inj, Finite.surjective_of_injective hg_inj⟩
  let π : Equiv.Perm (Fin n) := ge.trans w.symm
  let ρ' : Equiv.Perm (Fin n) := π.trans ρ
  refine ⟨i, j, hij, by rw [hfi]; omega, by rw [hfi, hfj], by rw [hfj]; omega, π, ρ', ?_⟩
  intro k
  have hwk : w (π k) = g k := by
    simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply, ge]
    rfl
  have hsumk := hw (π k)
  rw [hwk] at hsumk
  have hgval : ((g k).val : ℤ) =
      ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    simp only [g]
    by_cases hki : k = i
    · rw [hki]; simp [hij, hfi]; omega
    by_cases hkj : k = j
    · rw [hkj]; simp [hij.symm, hfj]; omega
    simp [hki, hkj]
  simp only [ρ', Equiv.trans_apply]
  omega

theorem main : H1 → H2 → OMA.R_binary_xrays_of_permutations_score_sequences_R2.H1 := by
  intro h₁ h₂ n b
  dsimp only
  intro hl hs ha hnf hrep
  have hr := score_range b hs ha
  let f : Fin n → Fin n := fun k => ⟨(b k).toNat, by have := hr k; omega⟩
  have hf_val : ∀ k : Fin n, ((f k).val : ℤ) = b k := fun k => Int.toNat_of_nonneg (hr k).1
  obtain ⟨uZ, ⟨i₀, j₀, hij₀, hbi₀, hbj₀⟩, huZ_uniq⟩ := hrep
  let u : Fin n := f i₀
  have hu_val : (u.val : ℤ) = uZ := by rw [hf_val, hbi₀]
  have hu_rep : ∃ i j : Fin n, i ≠ j ∧ f i = u ∧ f j = u := by
    refine ⟨i₀, j₀, hij₀, rfl, Fin.ext ?_⟩
    have h1 := hf_val j₀
    have h2 := hf_val i₀
    omega
  have hu_uniq : ∀ v : Fin n, v ≠ u → ∀ i j : Fin n, f i = v → f j = v → i = j := by
    intro v hvu i j hfi hfj
    by_contra hij
    have hvZ : (v.val : ℤ) = uZ := huZ_uniq (v.val : ℤ) ⟨i, j, hij, by rw [← hf_val, hfi], by rw [← hf_val, hfj]⟩
    exact hvu (Fin.ext (by omega))
  have hs_f : (∑ i : Fin n, ((f i).val : ℤ)) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
    simp_rw [hf_val]; exact hs
  have hl_f : Function.Injective (fun i : Fin n => (f i).val + i.val) := by
    intro i j hij
    dsimp only at hij
    apply hl
    dsimp only
    have hi := hf_val i
    have hj := hf_val j
    omega
  let M : Finset (Fin n) := univ.filter (fun v : Fin n => ∀ k : Fin n, f k ≠ v)
  obtain ⟨hMne, ⟨v_lo, hv_lo_M, hv_lo_lt⟩, ⟨v_hi, hv_hi_M, hv_hi_gt⟩⟩ :=
    missing_nonempty_lt_gt f u hu_rep hu_uniq hs_f
  let p : Fin n := M.min' hMne
  let q : Fin n := M.max' hMne
  have hpM : ∀ k : Fin n, f k ≠ p := (mem_filter.mp (min'_mem M hMne)).2
  have hqM : ∀ k : Fin n, f k ≠ q := (mem_filter.mp (max'_mem M hMne)).2
  have hp_min : ∀ v : Fin n, (∀ k : Fin n, f k ≠ v) → p ≤ v :=
    fun v hv => min'_le M v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hq_max : ∀ v : Fin n, (∀ k : Fin n, f k ≠ v) → v ≤ q :=
    fun v hv => le_max' M v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hpu : p < u := lt_of_le_of_lt (min'_le M v_lo hv_lo_M) hv_lo_lt
  have huq : u < q := lt_of_lt_of_le hv_hi_gt (le_max' M v_hi hv_hi_M)
  have hsl_iff := slack_ge_two_iff f u hu_rep hu_uniq hs_f p q hpM hqM hp_min hq_max hpu huq
  have hfree_iff : ∀ i j : Fin n,
      (b i ≤ b j ∧ ∀ t : ℤ, b i ≤ t → t ≤ b j →
        2 ≤ t * (t + 1) - 2 * ∑ k : Fin n, max (t - b k) 0) ↔
      (p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val) := by
    intro i j
    have hbi := hf_val i
    have hbj := hf_val j
    constructor
    · rintro ⟨hle, hsl⟩
      have h1 := (hsl_iff (b i) (hr i).1 (hr i).2).mp (by
        have := hsl (b i) le_rfl hle
        simp_rw [hf_val]; exact this)
      have h2 := (hsl_iff (b j) (hr j).1 (hr j).2).mp (by
        have := hsl (b j) hle le_rfl
        simp_rw [hf_val]; exact this)
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, fun t hti htj => ?_⟩
      have ht0 : 0 ≤ t := by omega
      have htn : t < (n : ℤ) := by have := q.isLt; omega
      have := (hsl_iff t ht0 htn).mpr ⟨by omega, by omega⟩
      simp_rw [hf_val] at this
      exact this
  have hgoal_of_f : (∃ i j : Fin n, i ≠ j ∧ p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧
      (f j).val < q.val ∧ ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
        ((f k).val : ℤ) - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
          ((π k).val : ℤ) = ((f (ρ k)).val : ℤ) + ((ρ k).val : ℤ)) →
      ∃ i j : Fin n, i ≠ j ∧
        (b i ≤ b j ∧ ∀ t : ℤ, b i ≤ t → t ≤ b j →
          2 ≤ t * (t + 1) - 2 * ∑ k : Fin n, max (t - b k) 0) ∧
        ∃ π ρ : Equiv.Perm (Fin n), ∀ k,
          b k - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
            ((π k).val : ℤ) = b (ρ k) + ((ρ k).val : ℤ) := by
    rintro ⟨i, j, hij, h1, h2, h3, π, ρ, hEq⟩
    refine ⟨i, j, hij, (hfree_iff i j).mpr ⟨h1, h2, h3⟩, π, ρ, fun k => ?_⟩
    have hk := hEq k
    rw [hf_val k, hf_val (ρ k)] at hk
    exact hk
  have hnf_f : ∀ i j : Fin n, j.val = i.val + 1 →
      ¬ (p.val < (f i).val ∧ (f i).val ≤ (f j).val ∧ (f j).val < q.val) := by
    intro i j hij h
    exact hnf i j hij ((hfree_iff i j).mpr h)
  by_cases hsr : ∃ (d : ℤ) (j : Fin n) (r : ℕ) (x : Fin (r + 1) → Fin n),
      0 < r ∧ Function.Injective x ∧
      (∀ t : Fin r, ((f (x t.castSucc)).val : ℤ) - d = ((x t.succ).val : ℤ)) ∧
      x (Fin.last r) = j ∧
      (((x 0).val + 1 = j.val ∧ (p.val : ℤ) < (j.val : ℤ) + d ∧
          (j.val : ℤ) + d ≤ ((f j).val : ℤ) ∧ (f j).val < q.val) ∨
       ((x 0).val = j.val + 1 ∧ p.val < (f j).val ∧
          ((f j).val : ℤ) ≤ (j.val : ℤ) + d ∧ (j.val : ℤ) + d < (q.val : ℤ)))
  · obtain ⟨d, j, r, x, hr_pos, hx_inj, hx_step, hx_end, hleft | hright⟩ := hsr
    · exact hgoal_of_f (shifted_reflection_left f p q d j r hr_pos x hx_inj hx_step hx_end
        hleft.1 hleft.2.1 hleft.2.2.1 hleft.2.2.2)
    · exact hgoal_of_f (shifted_reflection_right f p q d j r hr_pos x hx_inj hx_step hx_end
        hright.1 hright.2.1 hright.2.2.1 hright.2.2.2)
  by_cases hs1 : ∃ x y : Fin n, x ≠ y ∧ (f x).val + x.val = (f y).val + y.val + 1 ∧
      p.val < (f x).val ∧ (f x).val ≤ (f y).val ∧ (f y).val < q.val
  · obtain ⟨x, y, hxy, hsum, h1, h2, h3⟩ := hs1
    exact hgoal_of_f (elem_swap_one f p q x y hxy hsum h1 h2 h3)
  by_cases hs2 : ∃ x₁ y₁ x₂ y₂ : Fin n,
      x₁ ≠ y₁ ∧ x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ x₂ ≠ y₂ ∧
      (y₁.val = x₁.val + 1 ∨ (f x₁).val + x₁.val = (f y₁).val + y₁.val + 1) ∧
      (y₂.val = x₂.val + 1 ∨ (f x₂).val + x₂.val = (f y₂).val + y₂.val + 1) ∧
      (f x₂).val = (f y₁).val + 1 ∧
      p.val < (f x₁).val ∧ (f x₁).val ≤ (f y₂).val ∧ (f y₂).val < q.val
  · obtain ⟨x₁, y₁, x₂, y₂, h12, h13, h14, h23, h24, h34, ht1, ht2, hlk, h1, h2, h3⟩ := hs2
    exact hgoal_of_f (elem_swap_two f p q x₁ y₁ x₂ y₂ h12 h13 h14 h23 h24 h34 ht1 ht2 hlk h1 h2 h3)
  have hpq_ge : p.val + 2 ≤ q.val := by have := hpu; have := huq; omega
  by_cases hgap : q.val = p.val + 2
  · have hpu1 : p.val + 1 = u.val := by have := hpu; have := huq; omega
    have huq1 : q.val = u.val + 1 := by omega
    by_cases hfu : f u = u
    · obtain ⟨r, x, hr_pos, hx_inj, hx_step, hx0, hxr⟩ :=
        missing_reaches_u f u p hu_uniq hpM (ne_of_lt hpu)
      apply hgoal_of_f
      refine shifted_reflection_left f p q 0 u r hr_pos x hx_inj ?_ hxr ?_ ?_ ?_ ?_
      · intro t; rw [sub_zero, hx_step t]
      · rw [hx0]; exact hpu1
      · simp; exact hpu
      · simp [hfu]
      · rw [hfu]; exact huq
    · have hM_only : ∀ v : Fin n, v ≠ p → v ≠ q → ∃ k : Fin n, f k = v := by
        intro v hvp hvq
        by_contra hmiss
        push Not at hmiss
        have h1 := hp_min v hmiss
        have h2 := hq_max v hmiss
        have hvu : v = u := Fin.ext (by
          have : p.val ≤ v.val := h1
          have : v.val ≤ q.val := h2
          have : v.val ≠ p.val := fun h => hvp (Fin.ext h)
          have : v.val ≠ q.val := fun h => hvq (Fin.ext h)
          omega)
        subst hvu
        obtain ⟨i, _, _, hfi, _⟩ := hu_rep
        exact hmiss i hfi
      obtain ⟨w, ρ, hw⟩ := h₁ n f u (by omega) (by have := q.isLt; omega) hl_f
        (fun k hk => hpM k (Fin.ext (by omega)))
        (fun k hk => hqM k (Fin.ext (by omega)))
        (fun v hv1 hv2 => hM_only v (fun h => hv1 (by rw [h]; exact hpu1))
          (fun h => hv2 (by rw [h]; exact huq1)))
        hu_uniq
        (fun i j hij ⟨hi, hj⟩ => hnf_f i j hij ⟨by rw [hi]; exact hpu, by rw [hi, hj], by rw [hj]; exact huq⟩)
        hfu
        (fun d j r x hr_pos hx_inj hx_step hx_end hfj hjd => by
          constructor
          · intro h0
            exact hsr ⟨d, j, r, x, hr_pos, hx_inj, hx_step, hx_end,
              Or.inl ⟨h0, by omega, by rw [hfj]; omega, by rw [hfj]; exact huq⟩⟩
          · intro h0
            exact hsr ⟨d, j, r, x, hr_pos, hx_inj, hx_step, hx_end,
              Or.inr ⟨h0, by rw [hfj]; exact hpu, by rw [hfj]; omega, by omega⟩⟩)
        (fun x y hxy hsum ⟨hx, hy⟩ =>
          hs1 ⟨x, y, hxy, hsum, by rw [hx]; exact hpu, by rw [hx, hy], by rw [hy]; exact huq⟩)
        (fun x₁ y₁ x₂ y₂ h12 h13 h14 h23 h24 h34 ht1 ht2 hlk ⟨hx1, hy2⟩ =>
          hs2 ⟨x₁, y₁, x₂, y₂, h12, h13, h14, h23, h24, h34, ht1, ht2, hlk,
            by rw [hx1]; exact hpu, by rw [hx1, hy2], by rw [hy2]; exact huq⟩)
      exact hgoal_of_f (near_perm_finish f p u q hpu1 huq1 hu_rep hu_uniq hpM hqM hM_only w ρ hw)
  · apply hgoal_of_f
    refine h₂ n f p u q hpu huq (by omega) hl_f hs_f hpM hqM ?_ ?_ hu_uniq hnf_f ?_ ?_ ?_
    · intro v hv
      by_contra hmiss; push Not at hmiss
      have : p.val ≤ v.val := hp_min v hmiss
      omega
    · intro v hv
      by_contra hmiss; push Not at hmiss
      have : v.val ≤ q.val := hq_max v hmiss
      omega
    · intro d j r x hr_pos hx_inj hx_step hx_end
      exact ⟨fun h => hsr ⟨d, j, r, x, hr_pos, hx_inj, hx_step, hx_end, Or.inl h⟩,
             fun h => hsr ⟨d, j, r, x, hr_pos, hx_inj, hx_step, hx_end, Or.inr h⟩⟩
    · intro x y hxy hsum ⟨h1, h2, h3⟩
      exact hs1 ⟨x, y, hxy, hsum, h1, h2, h3⟩
    · intro x₁ y₁ x₂ y₂ h12 h13 h14 h23 h24 h34 ht1 ht2 hlk ⟨h1, h2, h3⟩
      exact hs2 ⟨x₁, y₁, x₂, y₂, h12, h13, h14, h23, h24, h34, ht1, ht2, hlk, h1, h2, h3⟩

end OMA.R_binary_xrays_of_permutations_score_sequences_R2_H1_R1
