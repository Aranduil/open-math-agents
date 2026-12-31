import OMAStatements.S_binary_xrays_of_permutations_score_sequences

-- Reduction binary-xrays-of-permutations-score-sequences.R2 of Is every tournament score sequence realised by a binary X-ray of a permutation?
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_binary_xrays_of_permutations_score_sequences_R2

open OMA.S_binary_xrays_of_permutations_score_sequences

-- Think of b as a score list in any order, with the labels b i + i all
-- distinct. The slack inequalities are the integral tournament constraints.
-- A move takes one point from the lower score and gives it to the higher.
-- Both assignments (to slots and to the original labels) may be replaced.
-- Only cases where no adjacent ascent is free of tight thresholds remain.

-- One repeated score value, of arbitrary multiplicity.
def H1 : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℤ),
    let slack := fun t : ℤ => t*(t+1) - 2*∑ k, max (t - b k) 0
    let rep := fun u : ℤ => ∃ i j : Fin n, i ≠ j ∧ b i = u ∧ b j = u
    let free := fun i j : Fin n => b i ≤ b j ∧ ∀ t, b i ≤ t → t ≤ b j → 2 ≤ slack t
    Function.Injective (fun i => b i + (i.val : ℤ)) →
    (∑ i, b i)*2 = (n : ℤ)*((n : ℤ)-1) →
    (∀ t, 0 ≤ slack t) →
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ free i j) →
    (∃! u, rep u) →
    ∃ i j : Fin n, i ≠ j ∧ free i j ∧ ∃ π ρ : Equiv.Perm (Fin n),
      ∀ k, b k - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
        ((π k).val : ℤ) = b (ρ k) + ((ρ k).val : ℤ)

-- At least two different repeated values.
def H2 : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℤ),
    let slack := fun t : ℤ => t*(t+1) - 2*∑ k, max (t - b k) 0
    let rep := fun u : ℤ => ∃ i j : Fin n, i ≠ j ∧ b i = u ∧ b j = u
    let free := fun i j : Fin n => b i ≤ b j ∧ ∀ t, b i ≤ t → t ≤ b j → 2 ≤ slack t
    Function.Injective (fun i => b i + (i.val : ℤ)) →
    (∑ i, b i)*2 = (n : ℤ)*((n : ℤ)-1) →
    (∀ t, 0 ≤ slack t) →
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ free i j) →
    (∃ u v, u ≠ v ∧ rep u ∧ rep v) →
    ∃ i j : Fin n, i ≠ j ∧ free i j ∧ ∃ π ρ : Equiv.Perm (Fin n),
      ∀ k, b k - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
        ((π k).val : ℤ) = b (ρ k) + ((ρ k).val : ℤ)

-- The X-ray equivalence lemmas through sorted_mem, and the final
-- construction of the equivalence, are adapted from the first reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/binary-xrays-of-permutations-score-sequences.R1.lean
-- Credit: @PaulClark4AWC

/-- The X-ray entry `x_m(w)` counts the `j` with `shiftedSeq w j = m`. -/
theorem xray_eq_card {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) :
    xray w m = (Finset.univ.filter (fun i => shiftedSeq w i = (m : ℤ))).card := by
  unfold xray
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (w i)]
  · have h1 : w.permMatrix ℕ i (w i) = 1 := by simp [Equiv.Perm.permMatrix]
    rw [h1]
    split_ifs <;> simp only [shiftedSeq] at * <;> omega
  · intro j _ hj
    have : w.permMatrix ℕ i j = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hj]
    rw [this, ite_self]
  · simp

/-- Counting through a permutation of the indices. -/
theorem card_comp_perm {n : ℕ} (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (p : ℤ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun i => p (v (σ i)))).card =
      (Finset.univ.filter (fun i => p (v i))).card := by
  have e : (Finset.univ.filter (fun i => p (v (σ i)))) =
      (Finset.univ.filter (fun i => p (v i))).map σ.symm.toEmbedding := by
    ext i; simp [Finset.mem_map_equiv]
  rw [e, Finset.card_map]

/-- For a monotone `x`, `x i ≤ t` holds exactly for the first `#{j | x j ≤ t}` indices. -/
theorem mono_mem_iff {n : ℕ} {x : Fin n → ℤ} (hx : Monotone x) (t : ℤ) (i : Fin n) :
    x i ≤ t ↔ (i : ℕ) < (Finset.univ.filter (fun j => x j ≤ t)).card := by
  constructor
  · intro h
    have hs : Finset.Iic i ⊆ Finset.univ.filter (fun j => x j ≤ t) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hx hj).trans h
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra h'
    have hs : Finset.univ.filter (fun j => x j ≤ t) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      have := hx (not_lt.1 hji)
      exact h' (this.trans hj)
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    omega

/-- Two monotone sequences with the same counts `#{j | · j ≤ t}` are equal. -/
theorem mono_eq_of_card {n : ℕ} {x y : Fin n → ℤ} (hx : Monotone x) (hy : Monotone y)
    (h : ∀ t, (Finset.univ.filter (fun j => x j ≤ t)).card =
      (Finset.univ.filter (fun j => y j ≤ t)).card) : x = y := by
  funext i
  apply le_antisymm
  · rw [mono_mem_iff hx, h]; exact (mono_mem_iff hy _ i).1 le_rfl
  · rw [mono_mem_iff hy, ← h]; exact (mono_mem_iff hx _ i).1 le_rfl

theorem card_of_rearr {n : ℕ} {x v : Fin n → ℤ} (h : IsIncreasingRearrangement x v)
    (p : ℤ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (x i))).card = (Finset.univ.filter (fun i => p (v i))).card := by
  obtain ⟨-, σ, hσ⟩ := h
  simp_rw [hσ]
  exact card_comp_perm v σ p

/-- The increasing rearrangement is unique. -/
theorem rearr_unique {n : ℕ} {x y v : Fin n → ℤ} (hx : IsIncreasingRearrangement x v)
    (hy : IsIncreasingRearrangement y v) : x = y :=
  mono_eq_of_card hx.1 hy.1 (fun t => by
    rw [card_of_rearr hx (· ≤ t), card_of_rearr hy (· ≤ t)])

theorem sort_rearr {n : ℕ} (v : Fin n → ℤ) : IsIncreasingRearrangement (v ∘ Tuple.sort v) v :=
  ⟨Tuple.monotone_sort v, Tuple.sort v, fun _ => rfl⟩

/-- Equal fibre sizes give equal counts `#{i | v i ≤ t}`. -/
theorem card_le_eq_of_fibers {n : ℕ} {v v' : Fin n → ℤ}
    (h : ∀ b, (Finset.univ.filter (fun i => v i = b)).card =
      (Finset.univ.filter (fun i => v' i = b)).card) (t : ℤ) :
    (Finset.univ.filter (fun i => v i ≤ t)).card =
      (Finset.univ.filter (fun i => v' i ≤ t)).card := by
  set T := (Finset.univ.image v ∪ Finset.univ.image v').filter (· ≤ t) with hT
  rw [Finset.card_eq_sum_card_fiberwise (f := v) (t := T),
    Finset.card_eq_sum_card_fiberwise (f := v') (t := T)]
  · refine Finset.sum_congr rfl (fun b hb => ?_)
    have hbt : b ≤ t := (Finset.mem_filter.1 hb).2
    rw [Finset.filter_filter, Finset.filter_filter]
    have e : ∀ u : Fin n → ℤ, (Finset.univ.filter (fun i => u i ≤ t ∧ u i = b)) =
        Finset.univ.filter (fun i => u i = b) := by
      intro u; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hi; exact ⟨hi ▸ hbt, hi⟩
    rw [e v, e v', h b]
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem v' (Finset.mem_univ i)),
      (Finset.mem_filter.1 hi).2⟩
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ i)),
      (Finset.mem_filter.1 hi).2⟩

theorem shiftedSeq_pos {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ shiftedSeq w i := by
  simp only [shiftedSeq]; omega

/-- Equal X-rays give equal fibres of `shiftedSeq`. -/
theorem fiber_eq_of_xray {n : ℕ} {w w' : Equiv.Perm (Fin n)} (h : xray w = xray w') (b : ℤ) :
    (Finset.univ.filter (fun i => shiftedSeq w i = b)).card =
      (Finset.univ.filter (fun i => shiftedSeq w' i = b)).card := by
  by_cases hb : 0 ≤ b
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [← xray_eq_card, ← xray_eq_card, h]
  · have e : ∀ u : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => shiftedSeq u i = b)) = ∅ := by
      intro u; ext i
      have := shiftedSeq_pos u i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [e w, e w']

/-- Equal X-rays give equal increasing rearrangements. -/
theorem sorted_eq_of_xray {n : ℕ} {w w' : Equiv.Perm (Fin n)} (h : xray w = xray w') :
    shiftedSeq w ∘ Tuple.sort (shiftedSeq w) = shiftedSeq w' ∘ Tuple.sort (shiftedSeq w') :=
  mono_eq_of_card (Tuple.monotone_sort _) (Tuple.monotone_sort _) (fun t => by
    rw [card_of_rearr (sort_rearr (shiftedSeq w)) (· ≤ t),
      card_of_rearr (sort_rearr (shiftedSeq w')) (· ≤ t)]
    exact card_le_eq_of_fibers (fiber_eq_of_xray h) t)

/-- Equal increasing rearrangements give equal X-rays. -/
theorem xray_eq_of_sorted {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    (h : shiftedSeq w ∘ Tuple.sort (shiftedSeq w) = shiftedSeq w' ∘ Tuple.sort (shiftedSeq w')) :
    xray w = xray w' := by
  funext m
  rw [xray_eq_card, xray_eq_card, ← card_of_rearr (sort_rearr (shiftedSeq w)) (· = (m : ℤ)),
    ← card_of_rearr (sort_rearr (shiftedSeq w')) (· = (m : ℤ)), h]

/-- A binary X-ray means `shiftedSeq w` takes distinct values. -/
theorem inj_of_binary {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : IsBinaryXray w) :
    Function.Injective (shiftedSeq w) := by
  intro i j hij
  by_contra hne
  have hb0 : 0 ≤ shiftedSeq w i := le_trans zero_le_one (shiftedSeq_pos w i)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hb0
  have hcard : 2 ≤ xray w m := by
    rw [xray_eq_card, ← hm]
    have hs : ({i, j} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun k => shiftedSeq w k = shiftedSeq w i) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hij]
    calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hs
  have hmem : m ∈ Finset.Icc 1 (2 * n - 1) := by
    have h1 := (w i).isLt
    have h2 := i.isLt
    simp only [shiftedSeq] at hm
    rw [Finset.mem_Icc]; omega
  rcases hw m hmem with h | h <;> omega

/-- Conversely, distinct values give a binary X-ray. -/
theorem binary_of_inj {n : ℕ} {w : Equiv.Perm (Fin n)} (h : Function.Injective (shiftedSeq w)) :
    IsBinaryXray w := by
  intro m _
  have : xray w m ≤ 1 := by
    rw [xray_eq_card, Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h (ha.trans hb.symm)
  omega

/-- `k` distinct natural numbers add up to at least `k (k - 1) / 2`. -/
theorem sum_ge (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ a ∈ s, a := by
  refine Finset.induction_on_max s (by simp) ?_
  intro a s ha ih
  have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
  rw [Finset.card_insert_eq_ite, Finset.sum_insert hnot]
  simp only [hnot, ↓reduceIte]
  have hc : s.card ≤ a := by
    have hs : s ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (ha x hx)
    simpa using Finset.card_le_card hs
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [h]; simp
  · obtain ⟨c, hc'⟩ : ∃ c, s.card = c + 1 := ⟨s.card - 1, by omega⟩
    rw [hc'] at ih hc ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith

/-- Any `k` entries of `shiftedSeq w` add up to at least `k ^ 2`. -/
theorem partial_ge {n : ℕ} (w : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    (J.card : ℤ) ^ 2 ≤ ∑ j ∈ J, shiftedSeq w j := by
  have h1 := sum_ge (J.image fun j : Fin n => (w j : ℕ))
  have h2 := sum_ge (J.image fun j : Fin n => (j : ℕ))
  have inj1 : Set.InjOn (fun j : Fin n => (w j : ℕ)) J :=
    fun a _ b _ h => w.injective (Fin.ext h)
  have inj2 : Set.InjOn (fun j : Fin n => (j : ℕ)) J := fun a _ b _ h => Fin.ext h
  rw [Finset.card_image_of_injOn inj1, Finset.sum_image inj1] at h1
  rw [Finset.card_image_of_injOn inj2, Finset.sum_image inj2] at h2
  have e : ∑ j ∈ J, shiftedSeq w j =
      (((∑ j ∈ J, (w j : ℕ)) + J.card + (∑ j ∈ J, (j : ℕ)) : ℕ) : ℤ) := by
    simp only [shiftedSeq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [e]
  have key : J.card ^ 2 ≤ (∑ j ∈ J, (w j : ℕ)) + J.card + (∑ j ∈ J, (j : ℕ)) := by
    rcases Nat.eq_zero_or_pos J.card with h | h
    · rw [h]; simp
    · obtain ⟨c, hc⟩ : ∃ c, J.card = c + 1 := ⟨J.card - 1, by omega⟩
      rw [hc] at h1 h2 ⊢
      simp only [Nat.add_sub_cancel] at h1 h2
      nlinarith
  exact_mod_cast key

/-- All entries of `shiftedSeq w` add up to `n ^ 2`. -/
theorem total_sum {n : ℕ} (w : Equiv.Perm (Fin n)) : ∑ j, shiftedSeq w j = (n : ℤ) ^ 2 := by
  have e1 : ∑ j : Fin n, (w j : ℕ) = ∑ j : Fin n, (j : ℕ) :=
    Equiv.sum_comp w (fun j => (j : ℕ))
  have e2 : (∑ j : Fin n, (j : ℕ)) * 2 = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
    exact Finset.sum_range_id_mul_two n
  have e : ∑ j, shiftedSeq w j =
      (((∑ j : Fin n, (w j : ℕ)) + n + (∑ j : Fin n, (j : ℕ)) : ℕ) : ℤ) := by
    simp only [shiftedSeq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [e, e1]
  have key : (∑ j : Fin n, (j : ℕ)) + n + (∑ j : Fin n, (j : ℕ)) = n ^ 2 := by
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at e2
      nlinarith
  exact_mod_cast key

theorem card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card = k := by
  have e : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map Fin.valEmbedding =
      Finset.range k := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e, Finset.card_range]

/-- Proposition 4 of the source: for a binary X-ray, the increasing rearrangement of
`shiftedSeq w` is a lattice point of the polytope. -/
theorem sorted_mem {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : IsBinaryXray w) :
    shiftedSeq w ∘ Tuple.sort (shiftedSeq w) ∈ latticePoints n := by
  set v := shiftedSeq w
  set σ := Tuple.sort v
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hkn
    have hmap : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (v ∘ σ) i =
        ∑ j ∈ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map σ.toEmbedding, v j := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    have := partial_ge w ((Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map σ.toEmbedding)
    rw [Finset.card_map, card_filter_lt hkn] at this
    exact this
  · show ∑ i, v (σ i) = (n : ℤ) ^ 2
    rw [Equiv.sum_comp σ v]; exact total_sum w
  · intro i j hij
    have hsm : StrictMono (v ∘ σ) :=
      (Tuple.monotone_sort v).strictMono_of_injective ((inj_of_binary hw).comp σ.injective)
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have := hsm hlt
    omega


open Finset

lemma idx_sum {n k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ univ.filter (fun i : Fin n => i.val < k), (i.val : ℤ))*2 =
    (k : ℤ)*((k : ℤ)-1) := by
  have e : (univ.filter (fun i : Fin n => i.val < k)).map Fin.valEmbedding = range k := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  have h : (∑ j ∈ range k, (j : ℤ))*2 = (k : ℤ)*((k : ℤ)-1) := by
    cases k with
    | zero => simp
    | succ k =>
      have h := Finset.sum_range_id_mul_two (k+1)
      rw [Nat.add_sub_cancel] at h
      push_cast
      rw [add_sub_cancel_right]
      have hc := congrArg (fun m : ℕ => (m : ℤ)) h
      push_cast at hc
      exact hc
  rw [← e, sum_map] at h
  exact h

lemma ordered {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ latticePoints n) :
    StrictMono x ∧ Monotone (fun i : Fin n => x i - 1 - (i.val : ℤ)) := by
  cases n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n =>
    constructor
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have := hx.2.2 i.castSucc i.succ (by simp)
      omega
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      have := hx.2.2 i.castSucc i.succ (by simp)
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega

lemma initial_score {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ latticePoints n) (t : ℤ) :
    0 ≤ t*(t+1) - 2*∑ i, max (t - (x i - 1 - (i.val : ℤ))) 0 := by
  let d := fun i : Fin n => x i - 1 - (i.val : ℤ)
  let J := univ.filter (fun i => d i ≤ t - 1)
  let k := J.card
  have hk : k ≤ n := by simpa using card_le_univ J
  have he : J = univ.filter (fun i : Fin n => i.val < k) := by
    ext i
    simp only [J, mem_filter, mem_univ, true_and]
    exact mono_mem_iff (ordered hx).2 (t-1) i
  have ht : ∑ i, max (t-d i) 0 = ∑ i ∈ J, (t-d i) := by
    unfold J
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> omega
  have hp : (k : ℤ)^2 ≤ ∑ i ∈ J, x i := by
    by_cases h : k = 0
    · have hJ : J = ∅ := card_eq_zero.mp h
      simp [h, hJ]
    rw [he]
    exact hx.1 k (by omega) hk
  have hi := idx_sum hk
  rw [← he] at hi
  have hm : 0 ≤ (t-(k:ℤ))*(t-(k:ℤ)+1) := by
    rcases le_or_gt (k : ℤ) t with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  change 0 ≤ t*(t+1) - 2*∑ i, max (t-d i) 0
  rw [ht]
  simp only [d, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  change 0 ≤ t*(t+1) - 2*((k:ℤ)*t - ((∑ i ∈ J, x i) - k - ∑ i ∈ J, (i.val : ℤ)))
  linarith

lemma sum_scores {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ latticePoints n) (σ : Equiv.Perm (Fin n)) :
    (∑ i, (x (σ i) - 1 - (i.val : ℤ)))*2 = (n : ℤ)*((n : ℤ)-1) := by
  have hi := idx_sum (le_refl n)
  have hu : univ.filter (fun i : Fin n => i.val < n) = univ :=
    filter_true_of_mem fun i _ => i.isLt
  rw [hu] at hi
  simp only [sum_sub_distrib, Equiv.sum_comp σ x, hx.2.1, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

lemma score_range {n : ℕ} (b : Fin n → ℤ)
    (hs : (∑ i, b i)*2 = (n : ℤ)*((n : ℤ)-1))
    (ha : ∀ t : ℤ, 0 ≤ t*(t+1) - 2*∑ i, max (t - b i) 0)
    (i : Fin n) : 0 ≤ b i ∧ b i < n := by
  constructor
  · have h := single_le_sum (f := fun j => max (0 - b j) 0)
      (fun j _ => le_max_right _ _) (mem_univ i)
    have := ha 0
    omega
  · let t : ℤ := (n : ℤ) - 1
    have ht : 2*(∑ j, (t - b j)) = t*(t+1) := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, t]
      linarith
    by_contra h
    have hlt : (∑ j, (t - b j)) < ∑ j, max (t - b j) 0 :=
      sum_lt_sum (fun j _ => le_max_left _ _) ⟨i, mem_univ _, by dsimp [t]; omega⟩
    linarith [ha t]

lemma get_move (h₁ : H1) (h₂ : H2) (n : ℕ) (b : Fin n → ℤ)
    (hl : Function.Injective (fun i => b i + (i.val : ℤ)))
    (hs : (∑ i, b i)*2 = (n : ℤ)*((n : ℤ)-1))
    (ha : ∀ t : ℤ, 0 ≤ t*(t+1) - 2*∑ k, max (t - b k) 0)
    (hbad : ¬ Function.Injective b) :
    ∃ i j : Fin n, i ≠ j ∧ (b i ≤ b j ∧ ∀ t, b i ≤ t → t ≤ b j →
      2 ≤ t*(t+1) - 2*∑ k, max (t - b k) 0) ∧ ∃ π ρ : Equiv.Perm (Fin n),
      ∀ k, b k - (if k = i then 1 else 0) + (if k = j then 1 else 0) +
        ((π k).val : ℤ) = b (ρ k) + ((ρ k).val : ℤ) := by
  let free := fun i j : Fin n => b i ≤ b j ∧ ∀ t, b i ≤ t → t ≤ b j →
    2 ≤ t*(t+1) - 2*∑ k, max (t - b k) 0
  by_cases h : ∀ i j : Fin n, j.val = i.val + 1 → ¬ free i j
  · let rep := fun u : ℤ => ∃ i j : Fin n, i ≠ j ∧ b i = u ∧ b j = u
    by_cases hu : ∃! u, rep u
    · exact h₁ n b hl hs ha h hu
    apply h₂ n b hl hs ha h
    unfold Function.Injective at hbad
    push Not at hbad
    obtain ⟨i, j, hij, hn⟩ := hbad
    have hr : rep (b i) := ⟨i, j, hn, rfl, hij.symm⟩
    by_contra hnot
    apply hu
    refine ⟨b i, hr, ?_⟩
    intro v hv
    by_contra hne
    exact hnot ⟨v, b i, hne, hv, hr⟩
  · push Not at h
    obtain ⟨i, j, hij, hfree⟩ := h
    have hn : i ≠ j := by omega
    refine ⟨i, j, hn, hfree, Equiv.swap i j, Equiv.refl _, ?_⟩
    intro k
    by_cases hi : k = i
    · subst k
      simp [hn]
      omega
    by_cases hj : k = j
    · subst k
      simp [hn.symm]
      omega
    simp [Equiv.swap_apply_def, hi, hj]

lemma move_sum {n : ℕ} (b : Fin n → ℤ) {i j : Fin n} (hn : i ≠ j) (f : ℤ → ℤ) :
    (∑ k, f (b k - (if k = i then 1 else 0) + (if k = j then 1 else 0))) =
    (∑ k, f (b k)) + (f (b i - 1) - f (b i)) + (f (b j + 1) - f (b j)) := by
  calc
    _ = ∑ k, (f (b k) + (if k = i then f (b i - 1) - f (b i) else 0) +
        (if k = j then f (b j + 1) - f (b j) else 0)) := by
      apply sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k
        simp [hn]
      by_cases hj : k = j
      · subst k
        simp [hn.symm]
      simp [hi, hj]
    _ = _ := by simp [sum_add_distrib]

lemma move_gain {n : ℕ} (b c : Fin n → ℤ) {i j : Fin n}
    (hn : i ≠ j) (hle : b i ≤ b j)
    (haf : ∀ t, b i ≤ t → t ≤ b j → 2 ≤ t*(t+1) - 2*∑ k, max (t - b k) 0)
    (ha : ∀ t : ℤ, 0 ≤ t*(t+1) - 2*∑ k, max (t - b k) 0)
    (π : Equiv.Perm (Fin n)) (he : ∀ k,
      c (π k) = b k - (if k = i then 1 else 0) + (if k = j then 1 else 0)) :
    (∀ t : ℤ, 0 ≤ t*(t+1) - 2*∑ k, max (t - c k) 0) ∧
      (∑ k, b k ^ 2) < ∑ k, c k ^ 2 := by
  have eq (f : ℤ → ℤ) : (∑ k, f (c k)) = (∑ k, f (b k)) +
      (f (b i - 1) - f (b i)) + (f (b j + 1) - f (b j)) := by
    rw [← Equiv.sum_comp π (fun i => f (c i))]
    simp only [he]
    exact move_sum b hn f
  constructor
  · intro t
    rw [eq (fun z => max (t-z) 0)]
    have ht := ha t
    by_cases h : b i ≤ t ∧ t ≤ b j
    · have := haf t h.1 h.2
      omega
    omega
  · rw [eq (fun z => z ^ 2)]
    linarith

lemma realize (h₁ : H1) (h₂ : H2) {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ latticePoints n) :
    ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w) := by
  classical
  let b := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) => x (σ i) - 1 - (i.val : ℤ)
  let good := fun σ => ∀ t : ℤ, 0 ≤ t*(t+1) - 2*∑ k, max (t - b σ k) 0
  let A := univ.filter good
  have hA : A.Nonempty :=
    ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, initial_score hx⟩⟩
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image A (fun σ => ∑ i, b σ i ^ 2) hA
  have ha : good σ := (mem_filter.mp hσ).2
  have hs : (∑ i, b σ i)*2 = (n : ℤ)*((n : ℤ)-1) := sum_scores hx σ
  have hx' := (ordered hx).1
  have hl : Function.Injective (fun i => b σ i + (i.val : ℤ)) := by
    intro i j e
    apply σ.injective
    apply hx'.injective
    dsimp only [b] at e
    omega
  have hi : Function.Injective (b σ) := by
    by_contra hbad
    obtain ⟨i,j,hn,⟨hle,haf⟩,π,ρ,he⟩ := get_move h₁ h₂ n (b σ) hl hs ha hbad
    let τ := π.symm.trans (ρ.trans σ)
    have hnew (k) : b τ (π k) =
        b σ k - (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      have hk := he k
      simp only [b, τ, Equiv.trans_apply, Equiv.symm_apply_apply] at hk ⊢
      omega
    obtain ⟨ha', hlt⟩ := move_gain (b σ) (b τ) hn hle haf ha π hnew
    exact (not_le.mpr hlt) (hmax τ (mem_filter.mpr ⟨mem_univ _, ha'⟩))
  have hr := score_range (b σ) hs ha
  let v : Fin n → Fin n := fun i => ⟨(b σ i).toNat, by have := hr i; omega⟩
  have hv : ∀ i, ((v i).val : ℤ) = b σ i := fun i => Int.toNat_of_nonneg (hr i).1
  have hj : Function.Injective v := by
    intro i j he
    apply hi
    rw [← hv i, ← hv j, he]
  let w := Equiv.ofBijective v ⟨hj, Finite.surjective_of_injective hj⟩
  have hw (i) : shiftedSeq w i = x (σ i) := by
    change ((v i).val : ℤ) + 1 + (i.val : ℤ) = x (σ i)
    rw [hv i]
    dsimp only [b]
    omega
  refine ⟨w, binary_of_inj ?_, hx'.monotone, σ.symm, ?_⟩
  · intro i j he
    rw [hw, hw] at he
    exact σ.injective (hx'.injective he)
  · intro i
    rw [hw, Equiv.apply_symm_apply]

theorem main : H1 → H2 → type_of% @OMA.S_binary_xrays_of_permutations_score_sequences.main := by
  intro h₁ h₂ n _hn
  have surj : ∀ x ∈ latticePoints n,
      ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w) :=
    fun _ hx => realize h₁ h₂ hx
  let F : binaryXrays n → latticePoints n := fun X =>
    ⟨shiftedSeq X.2.choose ∘ Tuple.sort (shiftedSeq X.2.choose),
      sorted_mem X.2.choose X.2.choose_spec.1⟩
  have hF : ∀ (w : Equiv.Perm (Fin n)) (X : binaryXrays n), (X : ℕ → ℕ) = xray w →
      (F X : Fin n → ℤ) = shiftedSeq w ∘ Tuple.sort (shiftedSeq w) := by
    intro w X hX
    exact sorted_eq_of_xray (X.2.choose_spec.2.trans hX)
  have hinj : Function.Injective F := by
    intro X Y hXY
    have h := congrArg Subtype.val hXY
    apply Subtype.ext
    rw [← X.2.choose_spec.2, ← Y.2.choose_spec.2]
    exact xray_eq_of_sorted h
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw, hr⟩ := surj x hx
    refine ⟨⟨xray w, w, hw, rfl⟩, Subtype.ext ?_⟩
    rw [hF w _ rfl]
    exact rearr_unique (sort_rearr _) hr
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun w hw => ?_⟩
  show IsIncreasingRearrangement (F ⟨xray w, w, hw, rfl⟩ : Fin n → ℤ) (shiftedSeq w)
  rw [hF w _ rfl]
  exact sort_rearr _

end OMA.R_binary_xrays_of_permutations_score_sequences_R2
