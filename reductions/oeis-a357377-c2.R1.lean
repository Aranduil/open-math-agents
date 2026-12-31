import OMAStatements.S_oeis_a357377_c2
import Mathlib

-- Reduction oeis-a357377-c2.R1
-- Credit: @thatoneguy006
-- Scott R. Shannon's A357377, corrected formalization by Sudharsan Rajendiran.
-- Thanks to @isaiahadams7 for the long-word witness and injectivity argument,
-- and @sunidhiashtekar for distinguishing old words from boundary occurrences.

namespace OMA.R_oeis_a357377_c2_R1

open OMA.S_oeis_a357377_c2
open scoped Classical

/-- Before appending term n+1, count its positive same-width shifts that
    have yet to occur as words. Each fixed shift beats √N on some interval
    beginning at any prescribed cutoff B. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    Nat.sqrt N < ((Finset.Ico B N).filter fun n =>
      m < a (n + 1) ∧
      (dstr (a (n + 1) - m)).length = (dstr (a (n + 1))).length ∧
      ¬ List.IsInfix (dstr (a (n + 1) - m)) ((terms n).reverse.flatMap dstr)).card

/-- Count all same-width matches that straddle the new boundary, even if
    the word has also occurred earlier. No freshness test in this estimate. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    ((Finset.range N).filter fun n =>
      m < a (n + 1) ∧
      (dstr (a (n + 1) - m)).length = (dstr (a (n + 1))).length ∧
      ∃ u v : List ℕ, u ≠ [] ∧ v ≠ [] ∧ dstr (a (n + 1) - m) = u ++ v ∧
        List.IsSuffix u ((terms n).reverse.flatMap dstr) ∧
        List.IsPrefix v (dstr (a (n + 1)))).card ≤ Nat.sqrt N

lemma crosses {D S X : List ℕ} (h : List.IsInfix D (S ++ X))
    (hs : ¬ List.IsInfix D S) (hx : ¬ List.IsInfix D X) :
    ∃ u v : List ℕ, u ≠ [] ∧ v ≠ [] ∧ D = u ++ v ∧
      List.IsSuffix u S ∧ List.IsPrefix v X := by
  obtain ⟨l, r, e⟩ := h
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨u, hu, hrest⟩ | ⟨w, _, hw⟩
  · rcases List.append_eq_append_iff.mp hrest with ⟨w, hw, _⟩ | ⟨v, hv, hvx⟩
    · exact (hs ⟨l, w, by rw [hu, hw, List.append_assoc]⟩).elim
    · refine ⟨u, v, ?_, ?_, hv, ⟨l, hu.symm⟩, ⟨r, hvx.symm⟩⟩
      · intro he
        apply hx
        exact ⟨[], r, by simpa [hv, he] using hvx.symm⟩
      · intro he
        apply hs
        exact ⟨l, [], by simpa [hv, he] using hu.symm⟩
  · exact (hx ⟨w, r, by rw [List.append_assoc]; exact hw.symm⟩).elim

lemma no_inside {x m : ℕ} (hm : 0 < m) (hx : m < x)
    (hl : (dstr (x - m)).length = (dstr x).length) :
    ¬ List.IsInfix (dstr (x - m)) (dstr x) := by
  intro h
  have he := h.eq_of_length hl
  have hp : x - m ≠ 0 := by omega
  have hq : x ≠ 0 := by omega
  have hd : Nat.digits 10 (x - m) = Nat.digits 10 x := by
    simpa [dstr, hp, hq] using congrArg List.reverse he
  have := Nat.digits_inj_iff.mp hd
  omega

lemma mem_bound {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht
      omega

lemma least_choice (l : List ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧
      ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))))
        (l.reverse.flatMap dstr)} (OMA.S_oeis_a357377_c2.next l) := by
  unfold OMA.S_oeis_a357377_c2.next
  apply isLeast_csInf
  let L := (l.reverse.flatMap dstr).length + l.sum
  have hL : L < 10 ^ L := Nat.lt_pow_self (by decide)
  have hsum : l.sum ≤ L := Nat.le_add_left _ _
  have hlen : (l.reverse.flatMap dstr).length ≤ L := Nat.le_add_right _ _
  refine ⟨l.headD 0 + 10 ^ L, by omega, ?_, ?_⟩
  · intro h
    have := mem_bound h
    omega
  · intro h
    have hle := h.length_le
    have he : Int.natAbs (((l.headD 0 + 10 ^ L : ℕ) : ℤ) - (l.headD 0 : ℤ)) = 10 ^ L := by
      rw [Nat.cast_add, add_sub_cancel_left, Int.natAbs_natCast]
    have hp : (10 : ℕ) ^ L ≠ 0 := by positivity
    rw [he, dstr, if_neg hp, List.length_reverse,
      Nat.length_digits _ _ (by decide) hp, Nat.log_pow (by decide)] at hle
    omega

lemma step (n : ℕ) : a (n + 1) = OMA.S_oeis_a357377_c2.next (terms n) := by
  simp [a, terms]

lemma positive {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n => rw [step]; exact (least_choice (terms n)).1.1

lemma earlier {k n : ℕ} (h : k ≤ n) : a k ∈ terms n := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    simp [this, a, terms]
  | succ n ih =>
    rw [terms, List.mem_cons]
    rcases Nat.eq_or_lt_of_le h with he | hl
    · exact Or.inl ((congrArg a he).trans (step n))
    · exact Or.inr (ih (by omega))

lemma occurs {m n : ℕ} (h : m ∈ terms n) : ∃ i, a i = m := by
  induction n with
  | zero =>
    simp [terms] at h
    exact ⟨0, by simp [h, a, terms]⟩
  | succ n ih =>
    rw [terms, List.mem_cons] at h
    rcases h with he | ht
    · exact ⟨n + 1, (step n).trans he.symm⟩
    · exact ih ht

lemma distinct {k n : ℕ} (h : k < n) : a k ≠ a n := by
  cases n with
  | zero => omega
  | succ n =>
    intro he
    apply (least_choice (terms n)).1.2.1
    rw [← step, ← he]
    exact earlier (by omega)

lemma escapes (m : ℕ) : ∃ B : ℕ, ∀ n ≥ B, m < a n := by
  induction m with
  | zero => exact ⟨1, fun _ hn => positive hn⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases h : ∃ i, a i = m + 1
    · obtain ⟨i, hi⟩ := h
      refine ⟨B + i + 1, fun n hn => ?_⟩
      have := hB n (by omega)
      have hne := distinct (show i < n by omega)
      omega
    · refine ⟨B, fun n hn => ?_⟩
      have := hB n hn
      have hne : a n ≠ m + 1 := fun he => h ⟨n, he⟩
      omega

/-- A permanent omission forces every sufficiently late shifted word to
    appear by the time its own term has been appended. -/
lemma blocked {m n : ℕ} (hm : 0 < m) (hmiss : ¬ ∃ i, a i = m)
    (hx : m < a (n + 1)) (hy : m < a (n + 2)) :
    List.IsInfix (dstr (a (n + 1) - m))
      ((terms n).reverse.flatMap dstr ++ dstr (a (n + 1))) := by
  by_contra hf
  apply (not_le_of_gt hy)
  change a (n + 1 + 1) ≤ m
  rw [step]
  apply (least_choice (terms (n + 1))).2
  refine ⟨hm, fun h => hmiss (occurs h), ?_⟩
  have he : Int.natAbs ((m : ℤ) - ((terms (n + 1)).headD 0 : ℤ)) = a (n + 1) - m := by
    change Int.natAbs ((m : ℤ) - (a (n + 1) : ℤ)) = _
    omega
  rw [he]
  simpa [terms, step] using hf

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357377_c2.main := by
  intro h1 h2
  refine ⟨fun _ hn => positive hn, ?_, ?_⟩
  · intro i _ j _ he
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct h he).elim
    · exact h
    · exact (distinct h he.symm).elim
  · intro m hm
    change 0 < m at hm
    suffices ∃ i, a i = m by
      obtain ⟨i, hi⟩ := this
      refine ⟨i, ?_, hi⟩
      change 1 ≤ i
      have hz : a 0 = 0 := by simp [a, terms]
      by_contra h
      have : i = 0 := by omega
      rw [this, hz] at hi
      omega
    by_contra hmiss
    obtain ⟨B, hB⟩ := escapes m
    obtain ⟨K, hK⟩ := h2 m hm
    obtain ⟨N, hN, hfresh⟩ := h1 m hm (B + K)
    apply not_le_of_gt hfresh
    refine le_trans (Finset.card_le_card ?_) (hK N (by omega))
    intro n hn
    obtain ⟨hi, hx, hl, hs⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hi
    have hnew := blocked hm hmiss hx (hB (n + 2) (by omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx, hl,
      crosses hnew hs (no_inside hm hx hl)⟩

end OMA.R_oeis_a357377_c2_R1
