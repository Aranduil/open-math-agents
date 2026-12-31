import OMAStatements.S_oeis_a268755

-- Reduction oeis-a268755.R2
-- Credit: @thatoneguy006
-- Source: László Kozma, https://oeis.org/A268755
-- Thanks to @kimihiro64 (PR 332237) and @SamPetkov (PR 293045) for
-- the first-occurrence and double-entry arguments for the small columns.
-- @Ho2ru's recency-deck computation informed the finite tests.

namespace OMA.R_oeis_a268755_R2

open OMA.S_oeis_a268755 (a build next)

/-- For zero or a label at least y, seek a return at lag y. Positive
    entries in the window must be at least their offset from its start. -/
def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ y → (x = 0 ∨ y ≤ x) →
    ∃ j : ℕ, a (j+1) = x ∧ a (j+1+y) = x ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ y → a (j+1+t) = 0 ∨ t ≤ a (j+1+t)

/-- A positive label below y cannot return at lag y with y different
    labels. Seek a return one step later, with the same window test. -/
def H2 : Prop :=
  ∀ x y : ℕ, 2 ≤ y → 0 < x → x < y →
    ∃ j : ℕ, a (j+1) = x ∧ a (j+1+y+1) = x ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ y → a (j+1+t) = 0 ∨ t ≤ a (j+1+t)

lemma first_split {u : ℕ} {l : List ℕ} (hu : u ∈ l) :
    ∃ p s : List ℕ, l = p ++ u :: s ∧ u ∉ p := by
  induction l with
  | nil => simp at hu
  | cons v l ih =>
    by_cases h : u = v
    · subst v
      exact ⟨[], l, rfl, by simp⟩
    obtain ⟨p, s, hp, hm⟩ := ih ((List.mem_cons.mp hu).resolve_left h)
    exact ⟨v :: p, s, by simp [hp], by simp [h, hm]⟩

lemma rank {u : ℕ} {p : List ℕ} (s : List ℕ) (hp : u ∉ p) :
    next (u :: (p ++ u :: s)) = (insert u p.toFinset).card := by
  rw [next, if_pos (by simp), List.idxOf_append_of_notMem hp,
    List.idxOf_cons_self, Nat.add_zero, List.take_length_add_append]
  apply congrArg Finset.card
  ext v
  simp <;> tauto

/-- A repetition among the last k labels forces an output in [1,k]. -/
lemma local_repeat {u : ℕ} {l : List ℕ} (s : List ℕ) (hu : u ∈ l) :
    0 < next (u :: (l ++ s)) ∧ next (u :: (l ++ s)) ≤ l.length := by
  obtain ⟨p, q, rfl, hp⟩ := first_split hu
  rw [List.append_assoc, List.cons_append, rank _ hp]
  have hcard := List.toFinset_card_le (l := u :: p)
  rw [List.toFinset_cons, List.length_cons] at hcard
  refine ⟨Finset.card_pos.mpr ⟨u, Finset.mem_insert_self _ _⟩, ?_⟩
  rw [List.length_append, List.length_cons]
  omega

/-- A positive rank small enough to fit the distinct prefix must come
    from a label of that prefix. -/
lemma in_prefix {u : ℕ} {p s : List ℕ} (hp : p.Nodup)
    (pos : 0 < next (u :: (p ++ s)))
    (small : next (u :: (p ++ s)) < p.length + 1) : u ∈ p := by
  by_contra hn
  have hmem : u ∈ s := by
    by_contra he
    rw [next, if_neg (by simp [hn, he])] at pos
    omega
  obtain ⟨q, t, rfl, hq⟩ := first_split hmem
  have absent : u ∉ p ++ q := by simp [hn, hq]
  rw [← List.append_assoc, rank _ absent, Finset.card_insert_of_notMem
    (by simpa using absent : u ∉ (p ++ q).toFinset)] at small
  have sub : p.toFinset ⊆ (p ++ q).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hv))
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hp] at le
  omega

lemma head_tail (j : ℕ) : a (j+1) :: (build j).tail = build j := by
  cases j <;> rfl

lemma extend (j n : ℕ) :
    build (j+n+1) = a (j+1+(n+1)) :: build (j+n) := by
  rw [show j+1+(n+1) = j+n+1+1 by omega]
  rfl

/-- The offset test keeps all first n+1 labels distinct. We retain their
    reverse history so that the next return can be evaluated exactly. -/
lemma window (j n : ℕ)
    (test : ∀ t : ℕ, 1 ≤ t → t ≤ n+1 → a (j+1+t) = 0 ∨ t ≤ a (j+1+t)) :
    ∃ p s : List ℕ, p.length = n ∧ p.Nodup ∧ a (j+1) ∉ p ∧
      build (j+n) = p ++ a (j+1) :: s := by
  induction n with
  | zero => exact ⟨[], (build j).tail, rfl, by simp, by simp, (head_tail j).symm⟩
  | succ n ih =>
    obtain ⟨p, s, len, nd, miss, hist⟩ := ih (fun t ht hu => test t ht (by omega))
    let u := a (j+1+(n+1))
    have fresh : u ∉ p ++ [a (j+1)] := by
      intro h
      obtain ⟨pos, le⟩ := local_repeat s h
      rw [List.append_assoc, List.singleton_append, ← hist] at pos le
      rw [List.length_append, List.length_singleton, len] at le
      have eq : a (j+1+(n+1+1)) = next (u :: build (j+n)) := by
        rw [show j+1+(n+1+1) = j+n+1+1+1 by omega]
        change next (build (j+n+1)) = _
        rw [extend j n]
      have hh := test (n+1+1) (by omega) le_rfl
      rw [eq] at hh
      omega
    have notin : u ∉ p := fun h => fresh (List.mem_append_left _ h)
    have ne : a (j+1) ≠ u := by
      intro h
      apply fresh
      simp [h]
    refine ⟨u :: p, s, by simp [len], List.nodup_cons.mpr ⟨notin, nd⟩,
      by simp [ne, miss], ?_⟩
    rw [show j + (n+1) = j+n+1 by omega, extend j n, hist]
    rfl

lemma positive_columns (h1 : H1) (h2 : H2) (x y : ℕ) (hy : 2 ≤ y) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = x ∧ a (i+1) = y := by
  obtain ⟨r, rfl⟩ : ∃ r, y = r+1 := ⟨y-1, by omega⟩
  by_cases easy : x = 0 ∨ r+1 ≤ x
  · obtain ⟨j, start, stop, test⟩ := h1 x (r+1) hy easy
    obtain ⟨p, s, len, nd, miss, hist⟩ := window j r test
    rw [start] at miss hist
    refine ⟨j+1+(r+1), by omega, stop, ?_⟩
    rw [show j+1+(r+1)+1 = j+r+1+1+1 by omega]
    change next (build (j+r+1)) = _
    rw [extend j r, stop, hist, rank _ miss, Finset.card_insert_of_notMem
      (by simpa using miss : x ∉ p.toFinset), List.toFinset_card_of_nodup nd, len]
  · obtain ⟨j, start, stop, test⟩ := h2 x (r+1) hy (by omega) (by omega)
    obtain ⟨p, s, len, nd, miss, hist⟩ := window j r test
    rw [start] at miss hist
    let u := a (j+1+(r+1))
    have old : build (j+r+1) = u :: (p ++ x :: s) := by
      rw [extend j r, hist]
    have value : next (u :: (p ++ x :: s)) = x := by
      rw [← old]
      rw [show j+1+(r+1)+1 = j+r+1+1+1 by omega] at stop
      exact stop
    have hu : u ∈ p := in_prefix (s := x :: s) nd (by rw [value]; omega) (by rw [value]; omega)
    have hne : x ≠ u := fun he => miss (he.symm ▸ hu)
    have absent : x ∉ u :: p := by simp [hne, miss]
    refine ⟨j+1+(r+1)+1, by omega, stop, ?_⟩
    rw [show j+1+(r+1)+1+1 = j+r+1+1+1+1 by omega]
    change next (build (j+r+1+1)) = _
    rw [build, old, value]
    change next (x :: ((u :: p) ++ x :: s)) = _
    rw [rank _ absent, List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu),
      Finset.card_insert_of_notMem (by simpa using miss : x ∉ p.toFinset),
      List.toFinset_card_of_nodup nd, len]

lemma first_gives_zero {x n : ℕ} (h : x ∈ build n) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = x ∧ a (i+1) = 0 := by
  induction n with
  | zero =>
    simp [build] at h
    subst x
    exact ⟨1, by decide, rfl, rfl⟩
  | succ n ih =>
    by_cases old : x ∈ build n
    · exact ih old
    rw [build, List.mem_cons] at h
    have he := h.resolve_right old
    refine ⟨n+2, by omega, he.symm, ?_⟩
    change next (next (build n) :: build n) = 0
    rw [← he, next, if_neg old]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268755.main := by
  intro h1 h2 x y hxy
  by_cases hy : 2 ≤ y
  · exact positive_columns h1 h2 x y hy
  rcases show y = 0 ∨ y = 1 by omega with rfl | rfl
  · obtain ⟨i, hi, hx, _⟩ := positive_columns h1 h2 x 2 le_rfl
    obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    apply first_gives_zero (n := n)
    rw [← head_tail n, hx]
    exact List.mem_cons_self ..
  · by_cases hz : x = 0
    · subst x
      exact ⟨2, by decide, rfl, rfl⟩
    have hx : x ≠ 1 := fun he => hxy (by simp [he])
    obtain ⟨i, hi, ha, hb⟩ := positive_columns h1 h2 x x (by omega)
    obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    refine ⟨n+1+1, by omega, hb, ?_⟩
    change next (a (n+1+1) :: build n) = 1
    rw [hb, ← head_tail n, ha]
    simp [next]

end OMA.R_oeis_a268755_R2
