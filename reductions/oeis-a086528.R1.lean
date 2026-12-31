import OMAStatements.S_oeis_a086528
import Mathlib

-- Credit: Sudharsan Rajendiran

namespace OMA.R_oeis_a086528_R1

open OMA.S_oeis_a086528 (next terms A055265 A086527)

private abbrev Available (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ (l.headD 0 + m).Prime

private theorem fresh (l : List ℕ) : ∃ m, Available l m := by
  obtain ⟨bound, hb⟩ := (l.toFinset.finite_toSet.bddAbove : BddAbove (↑l.toFinset : Set ℕ))
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (l.headD 0 + bound + 1)
  refine ⟨p - l.headD 0, by omega, ?_, ?_⟩
  · intro hm
    have := hb (show p - l.headD 0 ∈ (↑l.toFinset : Set ℕ) by simpa using hm)
    omega
  · rwa [Nat.add_sub_of_le (show l.headD 0 ≤ p by omega)]

private theorem next_spec (l : List ℕ) : Available l (next l) := Nat.sInf_mem (fresh l)

private noncomputable def term (n : ℕ) : ℕ := (terms n).headD 0

private theorem terms_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem term_succ (n : ℕ) : term (n + 1) = next (terms n) := rfl

private theorem term_pos (n : ℕ) : 0 < term n := by
  cases n with
  | zero => decide
  | succ n => exact (next_spec (terms n)).1

private theorem mem_terms_of_le {x i j : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction h with
  | refl => exact hx
  | step _ ih => exact List.mem_cons_of_mem _ ih

private theorem term_mem (n : ℕ) : term n ∈ terms n := by
  cases n with
  | zero => simp [term, terms]
  | succ n => exact List.mem_cons_self

private theorem term_not_mem {i j : ℕ} (h : i < j) : term j ∉ terms i := by
  cases j with
  | zero => omega
  | succ j =>
    intro hi
    exact (next_spec (terms j)).2.1 (mem_terms_of_le (by omega : i ≤ j) hi)

private theorem term_inj : Function.Injective term := by
  intro i j h
  rcases lt_trichotomy i j with hi | hij | hj
  · exact False.elim (term_not_mem hi (h ▸ term_mem i))
  · exact hij
  · exact False.elim (term_not_mem hj (h.symm ▸ term_mem j))

private theorem prefix_index {i n : ℕ} (hi : i ≤ n) : (terms n).reverse.getD i 0 = term i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    change ((next (terms n) :: terms n).reverse.getD i 0) = term i
    rw [List.reverse_cons]
    by_cases h : i ≤ n
    · rw [List.getD_append _ _ _ _ (by simp [terms_length]; omega)]
      exact ih h
    · obtain rfl : i = n + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by simp [terms_length]), List.length_reverse, terms_length,
        Nat.sub_self]
      rfl

/-- A positive sum index joins consecutive terms of the newest-first greedy list. -/
private theorem edge {i : ℕ} (hi : 1 ≤ i) : A086527 i = term (i - 1) + term i := by
  unfold A086527 A055265
  rw [prefix_index (by omega : i - 1 ≤ i), prefix_index (by omega : i + 1 - 1 ≤ i + 1)]
  simp

private abbrev Occurrences (p : ℕ) : Set ℕ := {i | 1 ≤ i ∧ A086527 i = p}

private noncomputable def smaller (i : ℕ) : ℕ := min (term (i - 1)) (term i)

private theorem smaller_inj (p : ℕ) : Set.InjOn smaller (Occurrences p) := by
  intro i (hi : 1 ≤ i ∧ A086527 i = p) j (hj : 1 ≤ j ∧ A086527 j = p) he
  have hsum := ((edge hi.1).symm.trans hi.2).trans (hj.2.symm.trans (edge hj.1))
  unfold smaller at he
  have hpair : (term (i - 1) = term (j - 1) ∧ term i = term j) ∨
      (term (i - 1) = term j ∧ term i = term (j - 1)) := by
    simp only [min_def] at he
    split at he <;> split at he <;> omega
  rcases hpair with h | h
  · exact term_inj h.2
  · have h₁ := term_inj h.1
    have h₂ := term_inj h.2
    omega

private theorem smaller_bounds {p i : ℕ} (hi : i ∈ Occurrences p) :
    smaller i ∈ Set.Icc 1 ((p - 1) / 2) := by
  obtain ⟨hi, he⟩ : 1 ≤ i ∧ A086527 i = p := hi
  rw [edge hi] at he
  have hp := term_pos (i - 1)
  have hq := term_pos i
  have hne : term (i - 1) ≠ term i := fun h => by have := term_inj h; omega
  change 1 ≤ smaller i ∧ smaller i ≤ (p - 1) / 2
  unfold smaller
  omega

/-- For any fixed sum, occurrences inject into the possible smaller positive summands. -/
theorem occurrence_bound (p : ℕ) :
    (Occurrences p).Finite ∧ (Occurrences p).ncard ≤ (p - 1) / 2 := by
  have hb := Set.finite_Icc (1 : ℕ) ((p - 1) / 2)
  have hfin : (Occurrences p).Finite :=
    (hb.subset (Set.image_subset_iff.2 (fun _ hi => smaller_bounds hi))).of_finite_image (smaller_inj p)
  refine ⟨hfin, (Set.ncard_le_ncard_of_injOn smaller (fun _ hi => smaller_bounds hi)
    (smaller_inj p) hb).trans ?_⟩
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private abbrev Represents (lo : ℕ) (spare l : List ℕ) : Prop :=
  ∀ k : ℕ, k ∈ l ↔ (0 < k ∧ k < lo) ∨ k ∈ spare

private theorem represents_cons {lo m : ℕ} {spare l : List ℕ} (h : Represents lo spare l) :
    Represents lo (m :: spare) (m :: l) := by
  intro k
  simp only [List.mem_cons, h]
  tauto

private def advance : ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, lo, spare => (lo, spare)
  | fuel + 1, lo, spare =>
    if lo ∈ spare then advance fuel (lo + 1) (spare.erase lo) else (lo, spare)

private theorem advance_spec {fuel lo : ℕ} {spare l : List ℕ} (hlo : 0 < lo)
    (h : Represents lo spare l) :
    0 < (advance fuel lo spare).1 ∧ Represents (advance fuel lo spare).1 (advance fuel lo spare).2 l := by
  induction fuel generalizing lo spare with
  | zero => exact ⟨hlo, h⟩
  | succ fuel ih =>
    unfold advance
    split_ifs with hm
    · apply ih (by omega)
      intro k
      rw [h]
      by_cases hkl : k = lo
      · subst k
        simp [hm, hlo]
      · rw [List.mem_erase_of_ne hkl]
        have he : k < lo + 1 ↔ k < lo := by omega
        rw [he]
    · exact ⟨hlo, h⟩

private def eligible (a lo : ℕ) (spare : List ℕ) (m : ℕ) : Bool :=
  decide (lo ≤ m ∧ m ∉ spare ∧ 2 ≤ a + m ∧ (a + m).minFac = a + m)

private theorem eligible_spec {lo m : ℕ} {spare l : List ℕ} (hlo : 0 < lo)
    (h : Represents lo spare l) : eligible (l.headD 0) lo spare m = true ↔ Available l m := by
  simp only [eligible, decide_eq_true_eq, Available, h, Nat.prime_def_minFac]
  constructor
  · rintro ⟨hl, hs, hp, hm⟩
    refine ⟨by omega, ?_, hp, hm⟩
    rintro (⟨_, hlt⟩ | hmem)
    · omega
    · exact hs hmem
  · rintro ⟨hm, hs, hp, hprime⟩
    exact ⟨Nat.le_of_not_gt (fun hlt => hs (Or.inl ⟨hm, hlt⟩)), fun hmem => hs (Or.inr hmem),
      hp, hprime⟩

private def stepCheck (a lo : ℕ) (spare : List ℕ) (m : ℕ) : Bool :=
  eligible a lo spare m && (List.range' lo (m - lo)).all (fun k => !eligible a lo spare k)

private theorem stepCheck_sound {lo m : ℕ} {spare l : List ℕ} (hlo : 0 < lo)
    (hr : Represents lo spare l) (h : stepCheck (l.headD 0) lo spare m = true) : next l = m := by
  rw [stepCheck, Bool.and_eq_true, eligible_spec hlo hr, List.all_eq_true] at h
  apply le_antisymm (Nat.sInf_le h.1)
  by_contra! hlt
  change next l < m at hlt
  have hn := (eligible_spec hlo hr).2 (next_spec l)
  have hlow : lo ≤ next l := (of_decide_eq_true hn).1
  have he := h.2 (next l) (List.mem_range'_1.2 ⟨hlow, by omega⟩)
  rw [hn] at he
  contradiction

private def traceCheck (a lo : ℕ) (spare : List ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
    let state := advance (spare.length + 1) lo (m :: spare)
    stepCheck a lo spare m && traceCheck m state.1 state.2 ms

private theorem traceCheck_sound {n lo : ℕ} {l spare : List ℕ} (hl : terms n = l) (hlo : 0 < lo)
    (hr : Represents lo spare l) {xs : List ℕ} (h : traceCheck (l.headD 0) lo spare xs = true) :
    terms (n + xs.length) = xs.reverse ++ l := by
  induction xs generalizing n l lo spare with
  | nil => simpa using hl
  | cons m ms ih =>
    unfold traceCheck at h
    obtain ⟨hm, hms⟩ := Bool.and_eq_true_iff.1 h
    have hs := advance_spec (fuel := spare.length + 1) hlo (represents_cons (m := m) hr)
    have ht : terms (n + 1) = m :: l := by rw [terms, hl, stepCheck_sound hlo hr hm]
    have he : n + (m :: ms).length = n + 1 + ms.length := by simp; omega
    rw [he, ih ht hs.1 hs.2 hms]
    simp

private def prefixSums (l : List ℕ) (n p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i => l.reverse.getD (i - 1) 0 + l.reverse.getD i 0 = p

private theorem prefix_count {l : List ℕ} {n p : ℕ} (hl : terms n = l)
    (hc : ∀ x : Fin p, 0 < x.val → x.val ∈ l) :
    (Occurrences p).ncard = (prefixSums l n p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, prefixSums, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, he⟩
    rw [edge hi] at he
    have ht := term_pos i
    have ht' := term_pos (i - 1)
    have hin : i ≤ n := by
      by_contra! hlt
      exact term_not_mem hlt (hl ▸ hc ⟨term i, by omega⟩ ht)
    rw [← hl, prefix_index (by omega : i - 1 ≤ n), prefix_index hin]
    exact ⟨⟨hi, hin⟩, he⟩
  · rintro ⟨⟨hi, hin⟩, he⟩
    rw [← hl, prefix_index (by omega : i - 1 ≤ n), prefix_index hin] at he
    exact ⟨hi, (edge hi).trans he⟩

private def trace : List ℕ := [
  2, 3, 4, 7, 6, 5, 8, 9, 10, 13, 16, 15, 14, 17, 12, 11, 18, 19,
  22, 21, 20, 23, 24, 29, 30, 31, 28, 25, 34, 27, 26, 33, 38, 35, 32, 39,
  40, 43, 36, 37, 42, 41, 48, 49, 52, 45, 44, 53, 50, 47, 54, 55, 46, 51,
  56, 57, 70, 61, 66, 65, 62, 69, 58, 73, 64, 63, 68, 59, 72, 67, 60, 71,
  78, 79, 84, 83, 74, 75, 76, 81, 82, 85, 88, 91, 90, 77, 80, 87, 86, 93,
  98, 95, 96, 97, 94, 99, 92, 89, 102, 109, 114, 113, 110, 101, 122, 105, 106, 117,
  112, 111, 100, 123, 104, 107, 116, 125, 108, 103, 120, 119, 132, 131, 126, 115, 118, 121,
  130, 127, 124, 133, 136, 135, 128, 129, 134, 137, 140, 141, 142, 139, 138, 143, 150, 157,
  154, 153, 158, 149, 144, 163, 148, 145, 162, 151, 156, 155, 152, 159, 172, 165, 146, 147,
  160, 171, 166, 181, 168, 169, 178, 175, 174, 173, 164, 167, 170, 161, 176, 177, 182, 185,
  188, 179, 180, 187, 186, 193, 190, 183, 184, 189, 194, 195, 202, 199, 198, 191, 192, 197,
  200, 201, 196, 205, 204, 215, 206, 203, 216, 217, 214, 207, 212, 209, 210, 211, 208, 213,
  218, 221, 222, 227, 230, 219, 220]

private def certifiedList : List ℕ := trace.reverse ++ [1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem trace_correct : terms 223 = certifiedList := by
  have hm : Represents 2 [] [1] := by
    intro k
    simp
    omega
  exact traceCheck_sound (n := 0) (xs := trace) rfl (by decide) hm (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem covered_certified : ∀ x : Fin 223, 0 < x.val → x.val ∈ certifiedList := by
  decide +kernel

private theorem certified_count {p n : ℕ} (hp : p.Prime) (hle : p ≤ 223)
    (hn : (prefixSums certifiedList 223 p).card = n) :
    ∃ q : ℕ, q.Prime ∧ (Occurrences q).Finite ∧ (Occurrences q).ncard = n := by
  have hc (x : Fin p) (hx : 0 < x.val) : x.val ∈ certifiedList :=
    covered_certified ⟨x, x.isLt.trans_le hle⟩ hx
  exact ⟨p, hp, (occurrence_bound p).1, (prefix_count trace_correct hc).trans hn⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The first nine prescribed counts hold globally. The trace contains every possible summand for each witness. -/
theorem small_counts {n : ℕ} (hn : n ≤ 8) :
    ∃ p : ℕ, p.Prime ∧ (Occurrences p).Finite ∧ (Occurrences p).ncard = n := by
  interval_cases n
  · exact certified_count (p := 2) (by decide) (by decide) (by decide)
  · exact certified_count (p := 3) (by decide) (by decide) (by decide)
  · exact certified_count (p := 11) (by decide) (by decide) (by decide)
  · exact certified_count (p := 53) (by decide) (by decide) (by decide)
  · exact certified_count (p := 29) (by decide) (by decide) (by decide)
  · exact certified_count (p := 97) (by decide) (by decide) (by decide)
  · exact certified_count (p := 211) (by decide) (by decide) (by decide)
  · exact certified_count (p := 127) (by decide) (by decide) (by decide)
  · exact certified_count (p := 223) (by decide) (by decide) (by decide)

/-- The remaining odd multiplicities. The sum must have enough distinct positive pairs. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → n % 2 = 1 → ∃ p : ℕ,
  p.Prime ∧ 2 * n + 1 ≤ p ∧ {i : ℕ | 1 ≤ i ∧ A086527 i = p}.ncard = n

/-- The remaining even multiplicities. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → n % 2 = 0 → ∃ p : ℕ,
  p.Prime ∧ 2 * n + 1 ≤ p ∧ {i : ℕ | 1 ≤ i ∧ A086527 i = p}.ncard = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086528.main := by
  intro h₁ h₂ n
  by_cases hn : n ≤ 8
  · exact small_counts hn
  have hw : ∃ p : ℕ, p.Prime ∧ 2 * n + 1 ≤ p ∧ (Occurrences p).ncard = n := by
    by_cases he : n % 2 = 0
    · exact h₂ n (by omega) he
    · exact h₁ n (by omega) (by omega)
  obtain ⟨p, hp, _, hc⟩ := hw
  exact ⟨p, hp, (occurrence_bound p).1, hc⟩

/-- The finite and extremal conditions remove all other obligations. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a086528.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have hw (n : ℕ) : ∃ p : ℕ, p.Prime ∧ 2 * n + 1 ≤ p ∧ (Occurrences p).ncard = n := by
      obtain ⟨p, hp, _, he⟩ := h n
      have hb := (occurrence_bound p).2
      rw [he] at hb
      exact ⟨p, hp, by have := hp.two_le; omega, he⟩
    exact ⟨fun n _ _ => hw n, fun n _ _ => hw n⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a086528_R1
