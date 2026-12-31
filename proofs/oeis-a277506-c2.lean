import OMAStatements.S_oeis_a277506_c2
import Mathlib

/-!
* In a finite order with a least and a greatest element, a function that is `1` at the top and the sum of its values at the
  covers everywhere else counts the maximal chains above an element (`M_card`).
* The covers of a triword raise one letter: the first `0` becomes `1`, any other `0` becomes `2`, and a `1` that is not the
  first letter becomes `2` (`covBy_up`, `exists_up`, `sum_covers`).
* So the number of ways to the top depends only on the number `z` of zeros and the number `k` of ones after the first
  letter, and on whether the first letter is `0` (`wt_covers`). If it is not, the number is `W k z`, with the recurrence
  `W k (z + 1) = k W (k - 1) (z + 1) + W (k + 1) z + z W k z` (`W_rec`).
* The solution is a sum over the weights `R z j`, and `W 0 z = z ^ z` follows from `∑ j, R r j x = (x + r) ^ r` (`R_sum`).
  This identity comes from the shift rule `R_shift`: it compares two expressions of the same sum at `x + 1`.
* From the word `0 ... 0` the first letter is raised at some point, which gives `a (n + 1) = (n + 1) ^ (n + 1) + (n + 1) a n`.
-/

open Finset

namespace OMA.S_oeis_a277506_c2

section numbers

/-- The weights: `R r j x`, with `∑ j, R r j x = (x + r) ^ r`. -/
private def R : ℕ → ℕ → ℕ → ℕ
  | 0, j, _ => if j = 0 then 1 else 0
  | r + 1, j, x => (x + r) * R r j x + (r + j) * (if j = 0 then 0 else R r (j - 1) x)

private lemma R_first (r x : ℕ) : R (r + 1) 0 x = (x + r) * R r 0 x := by simp [R]

private lemma R_next (r j x : ℕ) :
    R (r + 1) (j + 1) x = (x + r) * R r (j + 1) x + (r + j + 1) * R r j x := by
  simp [R, add_assoc]

private lemma R_shift (r : ℕ) : ∀ j x, R (r + 1) j (x + 1) = R (r + 1) j x + (r + j + 1) * R r j (x + 1) := by
  induction r with
  | zero =>
    intro j x
    rcases j with _ | _ | j <;> simp [R]
  | succ r ih =>
    intro j x
    rcases j with _ | j
    · have h1 := ih 0 x
      have h2 := R_first r (x + 1)
      have h3 := R_first (r + 1) (x + 1)
      have h4 := R_first (r + 1) x
      zify at *
      linear_combination h3 - h4 + (x + r + 1 : ℤ) * h1 - (r + 1 : ℤ) * h2
    · have h1 := ih (j + 1) x
      have h2 := ih j x
      have h3 := R_next r j (x + 1)
      have h4 := R_next (r + 1) j (x + 1)
      have h5 := R_next (r + 1) j x
      zify at *
      linear_combination h4 - h5 + (x + r + 1 : ℤ) * h1 + (r + j + 2 : ℤ) * h2 - (r + j + 2 : ℤ) * h3

private lemma R_zero (r : ℕ) : ∀ j x, r < j → R r j x = 0 := by
  induction r with
  | zero => intro j x h; simp [R]; omega
  | succ r ih =>
    intro j x h
    rw [R, ih j x (by omega), ih (j - 1) x (by omega)]
    simp

private lemma R_sum (r : ℕ) : ∀ x, ∑ j ∈ range (r + 1), R r j x = (x + r) ^ r := by
  induction r with
  | zero => intro x; simp [R]
  | succ r ih =>
    -- the shifted sum
    have key : ∀ x, ∑ j ∈ range (r + 2), R (r + 1) j x = (x + 1 + r) * ∑ j ∈ range (r + 1), R r j (x + 1) := by
      intro x
      have h1 : ∑ j ∈ range (r + 2), R (r + 1) j (x + 1) =
          (x + 1 + r) * ∑ j ∈ range (r + 1), R r j (x + 1) + ∑ j ∈ range (r + 1), (r + j + 1) * R r j (x + 1) := by
        rw [sum_congr rfl fun j _ => R.eq_2 .., sum_add_distrib, ← mul_sum, sum_range_succ _ (r + 1),
          R_zero r (r + 1) _ (by omega), add_zero]
        congr 1
        rw [sum_range_succ']
        simp [add_assoc]
      have h2 : ∑ j ∈ range (r + 2), R (r + 1) j (x + 1) =
          ∑ j ∈ range (r + 2), R (r + 1) j x + ∑ j ∈ range (r + 1), (r + j + 1) * R r j (x + 1) := by
        rw [sum_congr rfl fun j _ => R_shift r j x, sum_add_distrib, sum_range_succ (fun j => (r + j + 1) * _) (r + 1),
          R_zero r (r + 1) _ (by omega), mul_zero, add_zero]
      omega
    intro x
    rw [key, ih, pow_succ]
    push_cast
    ring

/-- The number of ways to the top from a word that starts with `1` and has `k` more ones and `z` zeros. -/
private def W (k z : ℕ) : ℕ := ∑ j ∈ range (z + 1), R z j 0 * (z + j + 1).ascFactorial k

private lemma W_zero_left (z : ℕ) : W 0 z = z ^ z := by
  simp only [W, Nat.ascFactorial_zero, mul_one, R_sum, zero_add]

private lemma W_zero_right (k : ℕ) : W k 0 = k.factorial := by
  simp [W, R, Nat.one_ascFactorial]

private lemma asc1 (s k : ℕ) : (s + 1) * (s + 1 + 1).ascFactorial k = (s + 1).ascFactorial (k + 1) := by
  rw [Nat.ascFactorial_succ]
  exact Nat.succ_ascFactorial (s + 1) k

private lemma asc2 (s k : ℕ) :
    (s + 1 + 1).ascFactorial k = k * (s + 1 + 1).ascFactorial (k - 1) + (s + 1).ascFactorial k := by
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, ← asc1 s k, Nat.ascFactorial_succ]
    ring

private lemma W_rec (k z : ℕ) : W k (z + 1) = k * W (k - 1) (z + 1) + (W (k + 1) z + z * W k z) := by
  have h1 : W k (z + 1) = k * W (k - 1) (z + 1) + ∑ j ∈ range (z + 2), R (z + 1) j 0 * (z + j + 1).ascFactorial k := by
    simp only [W, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show z + 1 + j + 1 = z + j + 1 + 1 by ring, asc2]
    ring
  have h2 : ∑ j ∈ range (z + 2), R (z + 1) j 0 * (z + j + 1).ascFactorial k =
      ∑ j ∈ range (z + 2), z * (R z j 0 * (z + j + 1).ascFactorial k) +
        ∑ j ∈ range (z + 1), R z j 0 * (z + j + 1).ascFactorial (k + 1) := by
    rw [sum_range_succ' _ (z + 1), sum_range_succ' _ (z + 1), R_first,
      add_right_comm (∑ j ∈ range (z + 1), z * _), ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [R_next, ← asc1 (z + j) k, show z + (j + 1) + 1 = z + j + 1 + 1 by ring]
      ring
    · ring
  rw [h1, h2, sum_range_succ _ (z + 1), R_zero z (z + 1) _ (by omega), zero_mul, mul_zero, add_zero, ← mul_sum,
    add_comm (z * _)]
  rfl

end numbers

section flags
variable {α : Type*} [PartialOrder α]

/-- The maximal chains of the elements above `u`. -/
private def M (u : α) : Set (Set α) :=
  {c | IsChain (· ≤ ·) c ∧ c ⊆ Set.Ici u ∧ ∀ c', IsChain (· ≤ ·) c' → c' ⊆ Set.Ici u → c ⊆ c' → c' ⊆ c}

private lemma M_mem {u : α} {c : Set α} (h : c ∈ M u) : u ∈ c :=
  h.2.2 (insert u c) (h.1.insert fun b hb _ => Or.inl (h.2.1 hb)) (Set.insert_subset le_rfl h.2.1)
    (Set.subset_insert _ _) (Set.mem_insert _ _)

private lemma M_insert {u v : α} (huv : u ⋖ v) {c : Set α} (h : c ∈ M v) : insert u c ∈ M u := by
  refine ⟨h.1.insert fun b hb _ => Or.inl (huv.le.trans (h.2.1 hb)),
    Set.insert_subset le_rfl fun b hb => huv.le.trans (h.2.1 hb), fun c' h1 h2 h3 w hw => ?_⟩
  by_cases hwu : w = u
  · exact hwu ▸ Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ (h.2.2 (c' \ {u}) (h1.mono Set.diff_subset) ?_ ?_ ⟨hw, hwu⟩)
  · rintro x ⟨hx, hxu⟩
    have hxu' : u < x := lt_of_le_of_ne (h2 hx) (Ne.symm hxu)
    rcases h1.total hx (h3 (Set.mem_insert_of_mem _ (M_mem h))) with h4 | h4
    · exact (eq_of_le_of_not_lt h4 (huv.2 hxu')).ge
    · exact h4
  · intro x hx
    refine ⟨h3 (Set.mem_insert_of_mem _ hx), fun hxu => ?_⟩
    have := h.2.1 hx
    rw [Set.mem_singleton_iff.mp hxu] at this
    exact huv.lt.not_ge this

variable [Finite α]

private lemma M_split {u t : α} (ht : ∀ x, x ≤ t) (hu : u ≠ t) {c : Set α} (h : c ∈ M u) :
    ∃ v, u ⋖ v ∧ c \ {u} ∈ M v := by
  have htc : t ∈ c := h.2.2 (insert t c) (h.1.insert fun b _ _ => Or.inr (ht b))
    (Set.insert_subset (ht u) h.2.1) (Set.subset_insert _ _) (Set.mem_insert _ _)
  obtain ⟨v, hv⟩ := (Set.toFinite (c \ {u})).exists_minimal ⟨t, htc, fun h => hu h.symm⟩
  have hmin : ∀ x ∈ c \ {u}, v ≤ x := fun x hx =>
    (h.1.total hx.1 hv.prop.1).elim (fun h' => hv.le_of_le hx h') id
  have huv : u < v := lt_of_le_of_ne (h.2.1 hv.prop.1) fun h' => hv.prop.2 h'.symm
  refine ⟨v, ⟨huv, fun w h1 h2 => ?_⟩, h.1.mono Set.diff_subset, hmin, fun c' h1 h2 h3 x hx => ?_⟩
  · have hw : w ∈ c := h.2.2 (insert w c) (h.1.insert fun b hb _ => ?_) (Set.insert_subset h1.le h.2.1)
      (Set.subset_insert _ _) (Set.mem_insert _ _)
    · exact (hmin w ⟨hw, h1.ne'⟩).not_gt h2
    · by_cases hb' : b = u
      · exact Or.inr (hb' ▸ h1.le)
      · exact Or.inl (h2.le.trans (hmin b ⟨hb, hb'⟩))
  · have hux : u < x := huv.trans_le (h2 hx)
    refine ⟨h.2.2 (insert u c') (h1.insert fun b hb _ => Or.inl (huv.le.trans (h2 hb)))
      (Set.insert_subset le_rfl fun b hb => huv.le.trans (h2 hb)) (fun y hy => ?_) (Set.mem_insert_of_mem _ hx), hux.ne'⟩
    by_cases hy' : y = u
    · exact hy' ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (h3 ⟨hy, hy'⟩)

omit [Finite α] in
private lemma M_top {t : α} (ht : ∀ x, x ≤ t) : M t = {{t}} := by
  ext c
  constructor
  · intro h
    have h1 := M_mem h
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨h1, fun x hx => le_antisymm (ht x) (h.2.1 hx)⟩
  · rintro rfl
    exact ⟨Set.subsingleton_singleton.isChain, by simp, fun c' _ h2 _ x hx => le_antisymm (ht x) (h2 hx)⟩

open Classical in
/-- A function that is the sum of its values at the covers counts maximal chains. -/
private lemma M_card [Fintype α] {t : α} (ht : ∀ x, x ≤ t) (w : α → ℕ) (h1 : w t = 1)
    (h2 : ∀ u, u ≠ t → w u = ∑ v with u ⋖ v, w v) (u : α) : (M u).ncard = w u := by
  induction u using (Finite.to_wellFoundedGT (α := α)).wf.induction with
  | _ u ih =>
    by_cases hu : u = t
    · rw [hu, M_top ht, Set.ncard_singleton, h1]
    · have hM : M u = ⋃ v ∈ (univ.filter fun v => u ⋖ v : Finset α), insert u '' M v := by
        ext c
        simp only [Set.mem_iUnion, mem_filter, mem_univ, true_and, Set.mem_image, exists_prop]
        constructor
        · intro h
          obtain ⟨v, hv, hc⟩ := M_split ht hu h
          exact ⟨v, hv, _, hc, by rw [Set.insert_diff_singleton, Set.insert_eq_of_mem (M_mem h)]⟩
        · rintro ⟨v, hv, d, hd, rfl⟩
          exact M_insert hv hd
      have hnot : ∀ {v : α}, u ⋖ v → ∀ {c : Set α}, c ∈ M v → u ∉ c := fun hv _ hc h =>
        hv.lt.not_ge (hc.2.1 h)
      have hdis : ∀ v ∈ (univ.filter fun v => u ⋖ v : Finset α), ∀ v' ∈ (univ.filter fun v => u ⋖ v : Finset α),
          v ≠ v' → Disjoint (insert u '' M v) (insert u '' M v') := by
        intro v hv v' hv' hne
        rw [Set.disjoint_left]
        rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
        have hv := (mem_filter.mp hv).2
        have hv' := (mem_filter.mp hv').2
        have hcc : c' = c := by
          have := congrArg (· \ {u}) h
          simpa [Set.insert_diff_of_mem, hnot hv hc, hnot hv' hc'] using this
        subst hcc
        exact hne (le_antisymm (hc.2.1 (M_mem hc')) (hc'.2.1 (M_mem hc)))
      have hinj : ∀ v ∈ (univ.filter fun v => u ⋖ v : Finset α), (insert u '' M v).ncard = w v := by
        intro v hv
        have hv := (mem_filter.mp hv).2
        rw [← ih v hv.lt]
        refine Set.InjOn.ncard_image fun c hc c' hc' h => ?_
        have := congrArg (· \ {u}) h
        simpa [Set.insert_diff_of_mem, hnot hv hc, hnot hv hc'] using this
      rw [hM, h2 u hu, ← sum_congr rfl hinj]
      have := (finite_toSet (univ.filter fun v => u ⋖ v : Finset α)).ncard_biUnion
        (s := fun v => insert u '' M v) (fun _ _ => Set.toFinite _) (fun v hv v' hv' h => hdis v hv v' hv' h)
      rw [finsum_mem_coe_finset] at this
      exact this

omit [Finite α] in
private lemma flag_card {b : α} (hb : ∀ x, b ≤ x) : Nat.card (Flag α) = (M b).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun s => ⟨s, s.chain_le, fun x _ => hb x, fun c' h1 _ h3 => (s.max_chain' h1 h3).ge⟩
      invFun := fun c => ⟨c.1, c.2.1, fun _ h1 h3 => Set.Subset.antisymm h3 (c.2.2.2 _ h1 (fun x _ => hb x) h3)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end flags

section triwords
variable {n : ℕ}

/-- The letter `i` of `u` can be raised. -/
private def Up (u : Triword n) (i : Fin n) : Prop := u.1 i = 0 ∨ (u.1 i = 1 ∧ (i : ℕ) ≠ 0)

/-- The letter `i` is a zero with no zero before it. -/
private def First (u : Triword n) (i : Fin n) : Prop := u.1 i = 0 ∧ ∀ j < i, u.1 j ≠ 0

open Classical in
/-- Raise the letter `i` as little as possible. -/
private noncomputable def raise (u : Triword n) (i : Fin n) : Fin n → Fin 3 :=
  Function.update u.1 i (if First u i then 1 else 2)

private lemma raise_valid {u : Triword n} {i : Fin n} (hi : Up u i) :
    (∀ k : Fin n, (k : ℕ) = 0 → raise u i k ≠ 2) ∧ ∀ k j, k < j → raise u i k = 0 → raise u i j ≠ 1 := by
  constructor
  · intro k hk
    by_cases h : k = i
    · subst h
      have hF : First u k := by
        rcases hi with hi | hi
        · exact ⟨hi, fun j hj => absurd hj (by rw [Fin.lt_def]; omega)⟩
        · exact absurd hk hi.2
      simp [raise, hF]
    · rw [raise, Function.update_of_ne h]
      exact u.2.1 k hk
  · intro k j hkj hk
    have hki : k ≠ i := by
      rintro rfl
      rw [raise, Function.update_self] at hk
      split_ifs at hk <;> simp at hk
    rw [raise, Function.update_of_ne hki] at hk
    by_cases h : j = i
    · subst h
      have hF : ¬ First u j := fun h => h.2 k hkj hk
      simp [raise, hF]
    · rw [raise, Function.update_of_ne h]
      exact u.2.2 k j hkj hk

private noncomputable def up (u : Triword n) (i : Fin n) (hi : Up u i) : Triword n := ⟨raise u i, raise_valid hi⟩

private lemma lt_raise {u : Triword n} {i : Fin n} (hi : Up u i) : u.1 i < raise u i i := by
  rw [raise, Function.update_self]
  split_ifs with h
  · rw [h.1]; decide
  · rcases hi with hi | hi
    · rw [hi]; decide
    · rw [hi.1]; decide

private lemma lt_up {u : Triword n} {i : Fin n} (hi : Up u i) : u < up u i hi := by
  refine lt_of_le_of_ne (fun j => ?_) fun h => (lt_raise hi).ne (congrFun (congrArg Subtype.val h) i)
  by_cases h : j = i
  · subst h; exact (lt_raise hi).le
  · exact (Function.update_of_ne h _ _).ge

/-- Below any greater word there is a raised letter. -/
private lemma exists_up {u v : Triword n} (h : u < v) : ∃ i hi, up u i hi ≤ v := by
  classical
  have hne : (univ.filter fun i => u.1 i ≠ v.1 i).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h'
    exact h.ne (Subtype.ext (funext fun i => not_not.mp (h' (mem_univ i))))
  set i := (univ.filter fun i => u.1 i ≠ v.1 i).min' hne with hi
  have h1 : u.1 i ≠ v.1 i := (mem_filter.mp (min'_mem _ hne)).2
  have h2 : ∀ j < i, u.1 j = v.1 j := fun j hj => by
    by_contra h'
    exact (min'_le _ j (mem_filter.mpr ⟨mem_univ _, h'⟩)).not_gt hj
  have h3 : u.1 i < v.1 i := lt_of_le_of_ne (h.le i) h1
  have hU : Up u i := by
    by_cases h0 : u.1 i = 0
    · exact Or.inl h0
    · have hu1 : u.1 i = 1 := by omega
      have hv2 : v.1 i = 2 := by omega
      exact Or.inr ⟨hu1, fun h => v.2.1 i h hv2⟩
  refine ⟨i, hU, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    change raise u i i ≤ _
    rw [raise, Function.update_self]
    split_ifs with hF
    · have := hF.1; omega
    · have hv1 : v.1 i ≠ 1 := by
        intro hv
        have hu0 : u.1 i = 0 := by omega
        apply hF
        refine ⟨hu0, fun k hk hk0 => ?_⟩
        exact v.2.2 k i hk ((h2 k hk).symm.trans hk0) hv
      omega
  · change raise u i j ≤ _
    rw [raise, Function.update_of_ne hj]
    exact h.le j

private lemma covBy_up {u : Triword n} {i : Fin n} (hi : Up u i) : u ⋖ up u i hi := by
  refine ⟨lt_up hi, fun w h1 h2 => ?_⟩
  have hw : ∀ j, j ≠ i → w.1 j = u.1 j := fun j hj =>
    le_antisymm ((h2.le j).trans (Function.update_of_ne hj _ _).le) (h1.le j)
  obtain ⟨k, hk, hk'⟩ := exists_up h1
  have hki : k = i := by
    by_contra hne
    have := hk' k
    rw [hw k hne] at this
    exact (lt_raise hk).not_ge this
  subst hki
  exact h2.not_ge hk'

private lemma up_inj {u : Triword n} {i j : Fin n} (hi : Up u i) (hj : Up u j) (h : up u i hi = up u j hj) : i = j := by
  by_contra hne
  have := congrFun (congrArg Subtype.val h) i
  change raise u i i = raise u j i at this
  have h' := lt_raise hi
  rw [this, raise, Function.update_of_ne hne] at h'
  exact h'.false

open Classical in
private lemma sum_covers (u : Triword n) (w : Triword n → ℕ) :
    ∑ v with u ⋖ v, w v = ∑ i : {i // Up u i}, w (up u i.1 i.2) := by
  symm
  refine sum_bij (fun i _ => up u i.1 i.2) (fun i _ => mem_filter.mpr ⟨mem_univ _, covBy_up i.2⟩)
    (fun i _ j _ h => Subtype.ext (up_inj i.2 j.2 h)) (fun v hv => ?_) (fun _ _ => rfl)
  have hv := (mem_filter.mp hv).2
  obtain ⟨i, hi, h⟩ := exists_up hv.lt
  exact ⟨⟨i, hi⟩, mem_univ _, eq_of_le_of_not_lt h (hv.2 (lt_up hi))⟩

end triwords

section count
variable {n : ℕ}
open Classical

/-- The number of ways to the top from the word `u`. -/
private noncomputable def P : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | z + 2 => W 0 (z + 1) + (z + 1) * P (z + 1)

private noncomputable def zeros (u : Triword n) : Finset (Fin n) := univ.filter fun i => u.1 i = 0
private noncomputable def ones (u : Triword n) : Finset (Fin n) := univ.filter fun i => u.1 i = 1 ∧ (i : ℕ) ≠ 0

private noncomputable def wt (u : Triword n) : ℕ :=
  if ∃ i ∈ zeros u, (i : ℕ) = 0 then P #(zeros u) else W #(ones u) #(zeros u)

private lemma zeros_up {u : Triword n} {i : Fin n} (hi : Up u i) : zeros (up u i hi) = (zeros u).erase i := by
  ext j
  simp only [zeros, mem_filter, mem_univ, true_and, mem_erase]
  by_cases h : j = i
  · subst h
    have : (up u j hi).1 j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) (lt_raise hi)).ne'
    simp [this]
  · simp only [h, ne_eq, not_false_eq_true, true_and]
    change raise u i j = 0 ↔ _
    rw [raise, Function.update_of_ne h]

private lemma ones_up {u : Triword n} {i : Fin n} (hi : Up u i) :
    ones (up u i hi) = if First u i ∧ (i : ℕ) ≠ 0 then insert i (ones u) else (ones u).erase i := by
  ext j
  by_cases h : j = i
  · subst h
    simp only [ones, mem_filter, mem_univ, true_and]
    change raise u j j = 1 ∧ _ ↔ _
    rw [raise, Function.update_self]
    by_cases h1 : First u j <;> by_cases h2 : (j : ℕ) = 0 <;> simp [h1, h2]
  · have : j ∈ ones (up u i hi) ↔ j ∈ ones u := by
      simp only [ones, mem_filter, mem_univ, true_and]
      change raise u i j = 1 ∧ _ ↔ _
      rw [raise, Function.update_of_ne h]
    rw [this]
    split_ifs <;> simp [h]

private lemma sum_up (u : Triword n) (f : Fin n → ℕ) :
    ∑ i : {i // Up u i}, f i = ∑ i ∈ ones u, f i + ∑ i ∈ zeros u, f i := by
  rw [← sum_union, ← sum_subtype (ones u ∪ zeros u) (p := Up u) ?_ f]
  · intro i
    simp only [ones, zeros, mem_union, mem_filter, mem_univ, true_and, Up]
    tauto
  · rw [Finset.disjoint_left]
    intro i h1 h2
    have := (mem_filter.mp h1).2.1
    rw [(mem_filter.mp h2).2] at this
    exact absurd this (by decide)

private lemma wt_covers (u : Triword n) (hu : (ones u).Nonempty ∨ (zeros u).Nonempty) :
    wt u = ∑ v with u ⋖ v, wt v := by
  rw [sum_covers]
  have hF : ∀ hz : (zeros u).Nonempty, First u ((zeros u).min' hz) := fun hz =>
    ⟨(mem_filter.mp (min'_mem _ hz)).2, fun j hj h =>
      (min'_le _ j (mem_filter.mpr ⟨mem_univ _, h⟩)).not_gt hj⟩
  have hF' : ∀ hz : (zeros u).Nonempty, ∀ i, First u i → i = (zeros u).min' hz := fun hz i hi =>
    le_antisymm (not_lt.mp fun h => hi.2 _ h (hF hz).1) (min'_le (zeros u) i (mem_filter.mpr ⟨mem_univ _, hi.1⟩))
  by_cases h0 : ∃ i ∈ zeros u, (i : ℕ) = 0
  · -- the word starts with a zero, so it has no ones
    obtain ⟨o, ho, ho0⟩ := h0
    have hz : (zeros u).Nonempty := ⟨o, ho⟩
    have hon : ones u = ∅ := by
      rw [ones, filter_eq_empty_iff]
      rintro j - ⟨h1, h2⟩
      exact u.2.2 o j (by rw [Fin.lt_def]; omega) (mem_filter.mp ho).2 h1
    have hoF : First u o := ⟨(mem_filter.mp ho).2, fun j hj => absurd hj (by rw [Fin.lt_def]; omega)⟩
    have key : ∀ i : {i // Up u i}, wt (up u i.1 i.2) =
        if i.1 = o then W 0 (#(zeros u) - 1) else P (#(zeros u) - 1) := by
      rintro ⟨i, hi⟩
      have hiz : i ∈ zeros u := by
        rcases hi with hi | hi
        · exact mem_filter.mpr ⟨mem_univ _, hi⟩
        · have h' : i ∈ ones u := mem_filter.mpr ⟨mem_univ i, hi⟩
          rw [hon] at h'
          exact absurd h' (notMem_empty _)
      have hc : #((zeros u).erase i) = #(zeros u) - 1 := card_erase_of_mem hiz
      rw [wt, zeros_up, ones_up, hc, hon]
      by_cases h : i = o
      · subst h
        rw [if_neg, if_neg (fun h => h.2 ho0), if_pos rfl]
        · simp
        · rintro ⟨j, hj, hj0⟩
          exact (mem_erase.mp hj).1 (Fin.ext (hj0.trans ho0.symm))
      · rw [if_pos ⟨o, mem_erase.mpr ⟨Ne.symm h, ho⟩, ho0⟩, if_neg h]
    rw [sum_congr rfl fun i _ => key i, sum_up u (fun i => if i = o then W 0 (#(zeros u) - 1) else P (#(zeros u) - 1)), hon,
      sum_empty, zero_add, ← add_sum_erase _ _ ho, if_pos rfl,
      sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), sum_const, card_erase_of_mem ho, wt,
      if_pos ⟨o, ho, ho0⟩, smul_eq_mul]
    have := card_pos.mpr hz
    generalize #(zeros u) = z at *
    rcases z with _ | _ | z
    · omega
    · simp [P, W_zero_left]
    · simp [P]
  · push Not at h0
    have h0' : ∀ i, ¬ ∃ j ∈ (zeros u).erase i, (j : ℕ) = 0 := by
      rintro i ⟨j, hj, hj0⟩
      exact h0 j (mem_of_mem_erase hj) hj0
    have hdis : ∀ i ∈ zeros u, i ∉ ones u := fun i hi hi' => by
      have := (mem_filter.mp hi').2.1
      rw [(mem_filter.mp hi).2] at this
      exact absurd this (by decide)
    have key : ∀ i : {i // Up u i}, wt (up u i.1 i.2) =
        if i.1 ∈ ones u then W (#(ones u) - 1) #(zeros u) else
          if First u i.1 then W (#(ones u) + 1) (#(zeros u) - 1) else W #(ones u) (#(zeros u) - 1) := by
      rintro ⟨i, hi⟩
      rw [wt, zeros_up, ones_up, if_neg (h0' i)]
      by_cases h1 : i ∈ ones u
      · have hz : i ∉ zeros u := fun h => hdis i h h1
        have hnF : ¬ First u i := fun h => hz (mem_filter.mpr ⟨mem_univ _, h.1⟩)
        rw [if_neg fun h => hnF h.1, if_pos h1, erase_eq_of_notMem hz, card_erase_of_mem h1]
      · have hz : i ∈ zeros u := by
          rcases hi with hi | hi
          · exact mem_filter.mpr ⟨mem_univ _, hi⟩
          · exact absurd (mem_filter.mpr ⟨mem_univ i, hi⟩) h1
        rw [if_neg h1, card_erase_of_mem hz]
        by_cases h2 : First u i
        · rw [if_pos ⟨h2, h0 i hz⟩, if_pos h2, card_insert_of_notMem h1]
        · rw [if_neg fun h => h2 h.1, if_neg h2, erase_eq_of_notMem h1]
    rw [sum_congr rfl fun i _ => key i, sum_up u (fun i => if i ∈ ones u then W (#(ones u) - 1) #(zeros u) else
          if First u i then W (#(ones u) + 1) (#(zeros u) - 1) else W #(ones u) (#(zeros u) - 1)),
      sum_congr rfl fun i hi => if_pos hi, sum_const, smul_eq_mul,
      sum_congr (s₁ := zeros u) rfl fun i hi => if_neg (hdis i hi), wt, if_neg (by push Not; exact h0)]
    by_cases hz : (zeros u).Nonempty
    · rw [← add_sum_erase _ _ (min'_mem _ hz), if_pos (hF hz),
        sum_congr rfl fun i hi => if_neg fun h => ne_of_mem_erase hi (hF' hz i h), sum_const,
        card_erase_of_mem (min'_mem _ hz), smul_eq_mul]
      have := card_pos.mpr hz
      obtain ⟨z, h⟩ : ∃ z, #(zeros u) = z + 1 := ⟨#(zeros u) - 1, by omega⟩
      rw [h, W_rec, Nat.add_sub_cancel]
    · rw [not_nonempty_iff_eq_empty.mp hz, sum_empty, card_empty, W_zero_right, W_zero_right, add_zero]
      have := card_pos.mpr (hu.resolve_right hz)
      exact (Nat.mul_factorial_pred this.ne').symm

end count

section final
open Classical

private lemma a_succ (n : ℕ) : a (n + 1) = (n + 1) ^ (n + 1) + (n + 1) * a n := by
  rw [a, sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.factorial_zero, one_mul, mul_one, add_comm, a, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := by have := mem_range.mp hk; omega
  rw [Nat.succ_sub hk, Nat.factorial_succ]
  have h2 := Nat.choose_mul_succ_eq n k
  rw [Nat.succ_sub hk] at h2
  simp only [Nat.succ_eq_add_one] at *
  calc (n + 1).choose k * k ^ k * ((n - k + 1) * (n - k).factorial)
      = ((n + 1).choose k * (n - k + 1)) * (k ^ k * (n - k).factorial) := by ring
    _ = n.choose k * (n + 1) * (k ^ k * (n - k).factorial) := by rw [h2]
    _ = _ := by ring

private lemma P_eq (n : ℕ) : P (n + 1) = a n := by
  induction n with
  | zero => simp [P, a]
  | succ n ih => rw [P, ih, a_succ, W_zero_left]

/-- The least word. -/
private def bot (n : ℕ) : Triword n := ⟨fun _ => 0, by simp⟩

/-- The greatest word. -/
private def top (n : ℕ) : Triword n :=
  ⟨fun i => if (i : ℕ) = 0 then 1 else 2, fun i h => by simp [h], fun i j _ h => by dsimp only at h; split_ifs at h <;> simp at h⟩

private lemma le_top' {n : ℕ} (u : Triword n) : u ≤ top n := by
  intro i
  change u.1 i ≤ if (i : ℕ) = 0 then 1 else 2
  split_ifs with h
  · have := u.2.1 i h; omega
  · omega

private lemma flags_eq (n : ℕ) : Nat.card (Flag (Triword (n + 1))) = a n := by
  rw [flag_card (b := bot (n + 1)) (fun u i => Fin.zero_le _),
    M_card (t := top (n + 1)) le_top' wt ?_ (fun u hu => ?_) (bot (n + 1)), ← P_eq]
  · have h : zeros (bot (n + 1)) = univ := filter_true_of_mem fun _ _ => rfl
    rw [wt, h, if_pos ⟨0, mem_univ _, rfl⟩, card_univ, Fintype.card_fin]
  · have h1 : zeros (top (n + 1)) = ∅ := by
      rw [zeros, filter_eq_empty_iff]
      intro i _
      simp only [top]
      split_ifs <;> decide
    have h2 : ones (top (n + 1)) = ∅ := by
      rw [ones, filter_eq_empty_iff]
      rintro i - ⟨h, h'⟩
      exact absurd h (by simp only [top, if_neg h']; decide)
    rw [wt, h1, h2]
    simp [W_zero_left]
  · rw [wt_covers u ?_]
    · by_contra h
      push Not at h
      apply hu
      apply Subtype.ext
      funext i
      have h1 : u.1 i ≠ 0 := fun h' =>
        notMem_empty i (h.2 ▸ (mem_filter.mpr ⟨mem_univ i, h'⟩ : i ∈ zeros u))
      have h2 : ¬ (u.1 i = 1 ∧ (i : ℕ) ≠ 0) := fun h' =>
        notMem_empty i (h.1 ▸ (mem_filter.mpr ⟨mem_univ i, h'⟩ : i ∈ ones u))
      have h3 := u.2.1 i
      change u.1 i = if (i : ℕ) = 0 then 1 else 2
      split_ifs with h0
      · have := h3 h0; omega
      · have : u.1 i ≠ 1 := fun h' => h2 ⟨h', h0⟩
        omega

end final

end OMA.S_oeis_a277506_c2

open OMA.S_oeis_a277506_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277506_c2.main := by
  exact ⟨flags_eq, by decide +kernel⟩
