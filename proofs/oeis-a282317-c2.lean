import OMAStatements.S_oeis_a282317_c2
import Mathlib

/-!
Proof of oeis-a282317-c2.

* The Thue-Morse word has no overlap (`tm_overlap`). Let u be the listed terms followed by the Thue-Morse word from its
  letter number 2 on. A cube in u with period L that starts at i with i + L > 10001 has an overlap in the Thue-Morse part.
  All others have L ≤ 10001 and end before 10001 + 2L; `check_periods` excludes them for each L with operations on
  binary numbers: the places where the word agrees with its shift by L have no run of length 2L (`noRun`). So u is
  cubefree (`cubeFree_u`).
* The earliest word exists, by a choice of the letters one after another (`exists_earliest`), and is unique.
* Where the list has a 1, a cubefree word cannot go on with 0 instead: every continuation has a cube after at most four
  more letters (`check_dead`). So the earliest word w does not come before u within the listed terms, and since u is
  cubefree it does not come after u either (`agree`).
-/

namespace OMA.S_oeis_a282317_c2

/-- The word `u` below, its first 30003 letters, as a binary number. -/
private def U : ℕ := 0x129325264a5929325264a64a4c94992c949929325325264a4c964a4c9499299293252c949929325325264a4c964a4c949929929325264b25264a4c94c94992964a4c949929929325264b25264a4c94c949929325929325265264a4c949a4c949929329325264a4d264a4c949949929325269929325264b25264a4c94c949929325929325264a64a4c94992c949929329325264a4d264a4c949949929325269325264a4ca4c94992934c949929325929325264a64a4c94992c949929325325264a4c964a4c949949929325269325264a4ca4c949929349929325265264a4c949a64a4c94b25264a4c94c949929325929325264a64a4c94992c949929325325264a5929325264a64a4c94992c949929325325264a4c964a4c9499299293252c949929325325264a4c964a4c949929929325264b25264a4ca4c949929349929325265264a4c949a4c949929329325264a4d325264a4c964a4c949929929325264b25264a4c94c949929325929325265264a4c949a4c949929329325264a4d264a4c949949929325269929325264b25264a4c94c949929325929325264a64a4c94992c949929329325264a4d264a4c949949929325269325264a4ca4c94992934c94992964a4c949929929325264b25264a4c94c949929325929325264a64a4c94b25264a4c94c949929325929325264a64a4c94992c949929325325264a5929325264a64a4c94992c949929325325264a4c964a4c949949929325269325264a4ca4c949929349929325265264a4c949a64a4c94992c949929325325264a4c964a4c949929929325264b25264a4ca4c949929349929325265264a4c949a4c949929329325264a4d325264a4c964a4c949929929325264b25264a4c94c949929325929325265264a4c949a4c949929329325264a4d264a4c9499499293252c949929325325264a4c964a4c949929929325264b25264a4c94c94992964a4c949929929325264b25264a4c94c949929325929325264a64a4c94b25264a4c94c949929325929325264a64a4c94992c949929329325264a4d264a4c949949929325269325264a4ca4c94992934c949929325929325264a64a4c94992c949929325325264a4c964a4c949949929325269325264a4ca4c949929349929325265264a4c949a64a4c94992c949929325325264a4c964a4c949929929325264b25264a4ca4c949929349929325265264a4c949a4c949929329325264a4d325264a5929325264a64a4c94992c949929325325264a4c964a4c9499299293252c949929325325264a4c964a4c949929929325264b25264a4c94c94992964a4c949929929325264b25264a4c94c949929325929325265264a4c949a4c949929329325264a4d264a4c949949929325269929325264b25264a4c94c949929325929325264a64a4c94992c949929329325264a4d264a4c949949929325269325264a4ca4c94992934c949929325929325264a64a4c94992c949929325325264a4c964a4c949949929325269325264a4ca4c949929349929325265264a4c949a64a4c94b25264a4c94c949929325929325264a64a4c94992c949929325325264a5929325264a64a4c94992c949929325325264a4c964a4c9499299293252c949929325325264a4c964a4c949929929325264b25264a4ca4c949929349929325265264a4c949a4c949929329325264a4d325264a4c964a4c949929929325264b25264a4c94c9499293259293252699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669966969966996966969969669966969969669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996966969966996966969969669966969966996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669966969966996966969969669966969969669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669966969966996966969969669966969969669699669969669699696699669699669969669966969969669699669969669966969966996966969969669966969966996966996696996966969966996966969969669966969969669699669969669966969966996966969969669966969969669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669966969966996966969969669966969969669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669966969966996966969969669966969969669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996966969966996966969969669966969966996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696699669699669969669699696699669699669969669966969969669699669969669699696699669699696696996699696699669699669969669699696699669699696696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996699696699

/-! ### The Thue-Morse word has no overlaps -/

/-- The Thue-Morse word. -/
private def tm (n : ℕ) : Bool :=
  if h : n = 0 then false else xor (n % 2 == 1) (tm (n / 2))
termination_by n
decreasing_by omega

private lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [tm, dif_neg (by omega), show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]
    simp

private lemma tm_odd (n : ℕ) : tm (2 * n + 1) = !tm n := by
  rw [tm, dif_neg (by omega), show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]
  simp

private lemma tm_step (n : ℕ) : tm (2 * n) ≠ tm (2 * n + 1) := by
  rw [tm_even, tm_odd]; cases tm n <;> simp

private lemma tm_three (x : ℕ) : ¬ (tm x = tm (x + 1) ∧ tm (x + 1) = tm (x + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
  · exact tm_step y h1
  · exact tm_step (y + 1) h2

private lemma tm_overlap (L : ℕ) (hL : 0 < L) (x : ℕ) : ¬ ∀ j ≤ L, tm (x + j) = tm (x + j + L) := by
  induction L using Nat.strong_induction_on generalizing x with
  | _ L ih =>
    intro h
    rcases Nat.even_or_odd' L with ⟨M, rfl | rfl⟩
    · rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
      · refine ih M (by omega) (by omega) y fun i hi => ?_
        have h1 := h (2 * i) (by omega)
        rwa [show 2 * y + 2 * i = 2 * (y + i) by ring, show 2 * (y + i) + 2 * M = 2 * (y + i + M) by ring, tm_even,
          tm_even] at h1
      · refine ih M (by omega) (by omega) y fun i hi => ?_
        have h1 := h (2 * i) (by omega)
        rw [show 2 * y + 1 + 2 * i = 2 * (y + i) + 1 by ring, show 2 * (y + i) + 1 + 2 * M = 2 * (y + i + M) + 1 by ring,
          tm_odd, tm_odd] at h1
        simpa using h1
    · rcases Nat.eq_zero_or_pos M with rfl | hM
      · exact tm_three x ⟨h 0 (by omega), h 1 (by omega)⟩
      · have alt1 : ∀ j < 2 * M + 1, tm (x + j) ≠ tm (x + j + 1) := by
          intro j hj
          rcases Nat.even_or_odd' (x + j) with ⟨y, hy | hy⟩
          · rw [hy]; exact tm_step y
          · have h1 := h j (by omega)
            have h2 := h (j + 1) (by omega)
            rw [← add_assoc] at h2
            rw [h1, h2, show x + j + (2 * M + 1) = 2 * (y + M + 1) by omega,
              show x + j + 1 + (2 * M + 1) = 2 * (y + M + 1) + 1 by omega]
            exact tm_step _
        have alt : ∀ j < 2 * (2 * M + 1), tm (x + j) ≠ tm (x + j + 1) := by
          intro j hj
          rcases Nat.lt_or_ge j (2 * M + 1) with hj1 | hj1
          · exact alt1 j hj1
          · obtain ⟨i, rfl⟩ : ∃ i, j = i + (2 * M + 1) := ⟨j - (2 * M + 1), by omega⟩
            have h1 := h i (by omega)
            have h2 := h (i + 1) (by omega)
            rw [show x + (i + (2 * M + 1)) = x + i + (2 * M + 1) by ring,
              show x + i + (2 * M + 1) + 1 = x + (i + 1) + (2 * M + 1) by ring, ← h1, ← h2]
            exact alt1 i (by omega)
        have two : ∀ a, x ≤ 2 * a → 2 * a + 2 ≤ x + 6 → tm a = tm (a + 1) := by
          intro a ha1 ha2
          have h1 := alt (2 * a - x) (by omega)
          have h2 := alt (2 * a + 1 - x) (by omega)
          rw [show x + (2 * a - x) = 2 * a by omega, tm_even, tm_odd] at h1
          rw [show x + (2 * a + 1 - x) = 2 * a + 1 by omega, show 2 * a + 1 + 1 = 2 * (a + 1) by ring, tm_even, tm_odd] at h2
          revert h2
          cases tm a <;> cases tm (a + 1) <;> simp
        exact tm_three ((x + 1) / 2) ⟨two _ (by omega) (by omega), two ((x + 1) / 2 + 1) (by omega) (by omega)⟩

/-! ### The earliest word -/

private lemma before_asymm {v w : ℕ → Fin 2} (h1 : Before v w) (h2 : Before w v) : False := by
  obtain ⟨n, a1, b1⟩ := h1
  obtain ⟨m, a2, b2⟩ := h2
  rcases lt_trichotomy n m with h | h | h
  · rw [a2 n h] at b1; exact lt_irrefl _ b1
  · subst h; exact lt_asymm b1 b2
  · rw [a1 m h] at b2; exact lt_irrefl _ b2

private lemma fin_cases2 (a : Fin 2) : a = 0 ∨ a = 1 := by omega

open Classical in
/-- Step `n` puts the letter `0` at the place `n`, if a cubefree word allows this. -/
private noncomputable def greedy (u : ℕ → Fin 2) : ℕ → ℕ → Fin 2
  | 0 => u
  | n + 1 => if h : ∃ v, CubeFree v ∧ (∀ i < n, v i = greedy u n i) ∧ v n = 0 then h.choose else greedy u n

private lemma exists_earliest (u : ℕ → Fin 2) (hu : CubeFree u) : ∃ w, IsEarliest w := by
  have cf : ∀ n, CubeFree (greedy u n) := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [greedy]
      split_ifs with h
      · exact h.choose_spec.1
      · exact ih
  have st : ∀ n, ∀ i < n, greedy u (n + 1) i = greedy u n i := by
    intro n i hi
    rw [greedy]
    split_ifs with h
    · exact h.choose_spec.2.1 i hi
    · rfl
  have lim : ∀ n, ∀ i < n, greedy u n i = greedy u (i + 1) i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i n with h | h
      · rw [st n i h, ih i h]
      · rw [show i = n by omega]
  refine ⟨fun n => greedy u (n + 1) n, ?_, ?_⟩
  · intro i L hL h
    refine cf (i + 3 * L) i L hL fun j hj => ?_
    rw [lim (i + 3 * L) (i + j) (by omega), lim (i + 3 * L) (i + j + L) (by omega)]
    exact h j hj
  · intro v hv hne
    classical
    have hex : ∃ n, v n ≠ greedy u (n + 1) n := by
      by_contra hc
      exact hne (funext fun n => by_contra fun h => hc ⟨n, h⟩)
    have h1 := Nat.find_spec hex
    have h2 : ∀ i < Nat.find hex, v i = greedy u (i + 1) i := fun i hi => not_not.mp (Nat.find_min hex hi)
    set n := Nat.find hex
    refine ⟨n, fun i hi => (h2 i hi).symm, ?_⟩
    rcases fin_cases2 (greedy u (n + 1) n) with h3 | h3 <;> rcases fin_cases2 (v n) with h4 | h4
    · rw [h3, h4] at h1; exact absurd rfl h1
    · simp only [h3, h4]; decide
    · exfalso
      have h5 : ∃ v, CubeFree v ∧ (∀ i < n, v i = greedy u n i) ∧ v n = 0 :=
        ⟨v, hv, fun i hi => by rw [h2 i hi, lim n i hi], h4⟩
      rw [greedy, dif_pos h5, h5.choose_spec.2.2] at h3
      exact absurd h3 (by decide)
    · rw [h3, h4] at h1; exact absurd rfl h1

private lemma earliest_unique {v w : ℕ → Fin 2} (hv : IsEarliest v) (hw : IsEarliest w) : v = w := by
  by_contra h
  exact before_asymm (hv.2 w hw.1 (Ne.symm h)) (hw.2 v hv.1 h)

/-! ### Words as binary numbers -/

/-- The letters `0, ..., n - 1` of `v` are the binary digits of `x`, the last letter at the lowest place. -/
private def Spells (x n : ℕ) (v : ℕ → Fin 2) : Prop :=
  ∀ j < n, x.testBit j = decide (v (n - 1 - j) = 1)

private def cubeAt (x n L : ℕ) : Bool :=
  Nat.blt 0 L && Nat.ble (3 * L) n && ((x ^^^ (x >>> L)) % 2 ^ (2 * L) == 0)

private lemma eq_of_dec {a b : Fin 2} (h : (decide (a = 1) ^^ decide (b = 1)) = false) : a = b := by
  revert h; revert a b; decide

private lemma cubeAt_sound {x n L : ℕ} {v : ℕ → Fin 2} (hr : Spells x n v) (hv : CubeFree v) : cubeAt x n L = false := by
  by_contra h
  rw [Bool.not_eq_false, cubeAt, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine hv (n - 3 * L) L h1 fun j hj => ?_
  have h4 : ((x ^^^ (x >>> L)) % 2 ^ (2 * L)).testBit (2 * L - 1 - j) = false := by rw [h3, Nat.zero_testBit]
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    hr _ (by omega), hr _ (by omega)] at h4
  have h5 := eq_of_dec h4
  rw [show n - 1 - (2 * L - 1 - j) = n - 3 * L + j + L by omega,
    show n - 1 - (L + (2 * L - 1 - j)) = n - 3 * L + j by omega] at h5
  exact h5.symm

private lemma rep_zero {x n : ℕ} {v : ℕ → Fin 2} (hr : Spells x n v) (h : v n = 0) : Spells (2 * x) (n + 1) v := by
  intro j hj
  cases j with
  | zero => rw [show n + 1 - 1 - 0 = n by omega, h, Nat.testBit_zero]; simp
  | succ j => rw [Nat.testBit_succ, show 2 * x / 2 = x by omega, hr j (by omega)]; congr 3; omega

private lemma rep_one {x n : ℕ} {v : ℕ → Fin 2} (hr : Spells x n v) (h : v n = 1) : Spells (2 * x + 1) (n + 1) v := by
  intro j hj
  cases j with
  | zero => rw [show n + 1 - 1 - 0 = n by omega, h, Nat.testBit_zero]; simp
  | succ j => rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega, hr j (by omega)]; congr 3; omega

/-- The block lengths that are needed. -/
private def Ls : List ℕ := [1, 3, 15, 2, 5, 81, 233, 441, 1779]

/-- No cubefree word continues the word `x` of length `n`. -/
private def dead : ℕ → ℕ → ℕ → Bool
  | 0, x, n => Ls.any (cubeAt x n)
  | d + 1, x, n => Ls.any (cubeAt x n) || (dead d (2 * x) (n + 1) && dead d (2 * x + 1) (n + 1))

private lemma dead_sound {v : ℕ → Fin 2} (hv : CubeFree v) (d : ℕ) : ∀ {x n : ℕ}, Spells x n v → dead d x n = false := by
  have h0 : ∀ {x n : ℕ}, Spells x n v → Ls.any (cubeAt x n) = false := by
    intro x n hr
    rw [List.any_eq_false]
    intro L _
    rw [cubeAt_sound hr hv]; decide
  induction d with
  | zero => intro x n hr; exact h0 hr
  | succ d ih =>
    intro x n hr
    rw [dead, h0 hr, Bool.false_or]
    rcases fin_cases2 (v n) with h | h
    · rw [ih (rep_zero hr h), Bool.false_and]
    · rw [ih (rep_one hr h), Bool.and_false]

/-! ### Looking for cubes with a given period -/

/-- `z` has no run of `t` ones, if bit `j` of `z` tells whether a run of length `k` starts at `j`. -/
private def noRun : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | s + 1, z, k, t => z == 0 || (if Nat.ble (2 * k) t then noRun s (z &&& (z >>> k)) (2 * k) t
      else z &&& (z >>> (t - k)) == 0)

private lemma noRun_sound {t j : ℕ} (s : ℕ) : ∀ {z k : ℕ}, 0 < k → k ≤ t → (∀ i, i + k ≤ t → z.testBit (j + i) = true) →
    noRun s z k t = false := by
  induction s with
  | zero => intros; rfl
  | succ s ih =>
    intro z k hk hkt h
    have h0 : (z == 0) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      have := h 0 (by omega)
      rw [Nat.zero_testBit] at this
      exact absurd this (by decide)
    rw [noRun, h0, Bool.false_or]
    split_ifs with h1
    · rw [Nat.ble_eq] at h1
      refine ih (by omega) h1 fun i hi => ?_
      rw [Nat.testBit_and, Nat.testBit_shiftRight, h i (by omega), show k + (j + i) = j + (i + k) by ring,
        h (i + k) (by omega)]
      rfl
    · rw [beq_eq_false_iff_ne]
      intro h2
      have h3 : (z &&& (z >>> (t - k))).testBit j = true := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, show t - k + j = j + (t - k) by ring, h (t - k) (by omega)]
        have := h 0 (by omega)
        rw [add_zero] at this
        rw [this]; rfl
      rw [h2, Nat.zero_testBit] at h3
      exact absurd h3 (by decide)

/-- No cube with period `L` in the word `V` of length `M`. -/
private def okPeriod (V M L : ℕ) : Bool :=
  noRun 20 ((V ^^^ (V >>> L)) % 2 ^ (M - L) ^^^ (2 ^ (M - L) - 1)) 1 (2 * L)

private lemma okPeriod_sound {V M L i : ℕ} {v : ℕ → Fin 2} (hr : Spells V M v) (hL : 0 < L) (hi : i + 3 * L ≤ M)
    (h : ∀ j < 2 * L, v (i + j) = v (i + j + L)) : okPeriod V M L = false := by
  refine noRun_sound (j := M - i - 3 * L) 20 one_pos (by omega) fun k hk => ?_
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.true_and,
    Nat.testBit_xor, Nat.testBit_shiftRight, hr _ (by omega), hr _ (by omega)]
  have h1 := h (2 * L - 1 - k) (by omega)
  rw [show M - 1 - (M - i - 3 * L + k) = i + (2 * L - 1 - k) + L by omega,
    show M - 1 - (L + (M - i - 3 * L + k)) = i + (2 * L - 1 - k) by omega, h1]
  simp

/-- `p` holds at `lo, ..., lo + 2^k - 1`. -/
private def allR (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | k + 1, lo => allR p k lo && allR p k (lo + 2 ^ k)

private lemma allR_sound (p : ℕ → Bool) (k : ℕ) : ∀ lo, allR p k lo = true → ∀ i < 2 ^ k, p (lo + i) = true := by
  induction k with
  | zero => intro lo h i hi; rw [pow_zero] at hi; rw [show lo + i = lo by omega]; exact h
  | succ k ih =>
    intro lo h i hi
    rw [allR, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    rcases Nat.lt_or_ge i (2 ^ k) with h1 | h1
    · exact ih lo h.1 i h1
    · have := ih _ h.2 (i - 2 ^ k) (by omega)
      rwa [show lo + 2 ^ k + (i - 2 ^ k) = lo + i by omega] at this


/-! ### The finite checks -/

/-- The Thue-Morse word, computed for `n < 2^s`. -/
private def tmf : ℕ → ℕ → Bool
  | 0, _ => false
  | s + 1, n => xor (n % 2 == 1) (tmf s (n / 2))

private lemma tmf_eq (s : ℕ) : ∀ n < 2 ^ s, tmf s n = tm n := by
  induction s with
  | zero => intro n hn; rw [pow_zero] at hn; rw [show n = 0 by omega, tm]; rfl
  | succ s ih =>
    intro n hn
    rw [tmf, ih _ (by rw [pow_succ] at hn; omega)]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [Nat.zero_div, tm]; rfl
    · conv_rhs => rw [tm, dif_neg (by omega)]

/-- The first 64 letters of the Thue-Morse word. -/
private def B : ℕ := 0x6996966996696996

private lemma tm_block (k : ℕ) : ∀ q b, b < 2 ^ k → tm (2 ^ k * q + b) = xor (tm q) (tm b) := by
  induction k with
  | zero =>
    intro q b hb
    rw [pow_zero] at hb
    rw [show b = 0 by omega, show tm 0 = false by rw [tm]; rfl, pow_zero, one_mul, add_zero, Bool.xor_false]
  | succ k ih =>
    intro q b hb
    rw [pow_succ] at hb
    rcases Nat.even_or_odd' b with ⟨c, rfl | rfl⟩
    · rw [show 2 ^ (k + 1) * q + 2 * c = 2 * (2 ^ k * q + c) by rw [pow_succ]; ring, tm_even, tm_even, ih q c (by omega)]
    · rw [show 2 ^ (k + 1) * q + (2 * c + 1) = 2 * (2 ^ k * q + c) + 1 by rw [pow_succ]; ring, tm_odd, tm_odd,
        ih q c (by omega), Bool.xor_not]

private lemma check_B : ∀ b < 64, B.testBit (63 - b) = tmf 6 b ∧ (2 ^ 64 - 1 - B).testBit (63 - b) = !tmf 6 b := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma check_blocks : allR (fun q => Nat.ble q 0 || Nat.ble 312 q ||
    (U >>> (20004 - 64 * (q + 1))) % 2 ^ 64 == (if tmf 9 q then 2 ^ 64 - 1 - B else B)) 9 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma check_first : allR (fun n => U.testBit (20001 - n) == tmf 15 (n + 2)) 7 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma check_last : allR (fun n => Nat.ble 20002 n || U.testBit (20001 - n) == tmf 15 (n + 2)) 6 19960 = true := by
  decide +kernel

private lemma tail_bits (n : ℕ) (hn : n < 20002) : U.testBit (20001 - n) = tm (n + 2) := by
  by_cases h1 : n + 2 < 64
  · have h := allR_sound _ 7 0 check_first n (by omega)
    rw [zero_add, beq_iff_eq] at h
    rw [h, tmf_eq 15 _ (by omega)]
  by_cases h2 : 19968 ≤ n + 2
  · have h := allR_sound _ 6 19960 check_last (n - 19960) (by omega)
    rw [show 19960 + (n - 19960) = n by omega, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rw [h.resolve_left (by omega), tmf_eq 15 _ (by omega)]
  · obtain ⟨q, b, hb, hq⟩ : ∃ q b, b < 64 ∧ n + 2 = 2 ^ 6 * q + b := ⟨(n + 2) / 64, (n + 2) % 64, by omega, by omega⟩
    have h := allR_sound _ 9 0 check_blocks q (by omega)
    rw [zero_add, Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, beq_iff_eq] at h
    have h3 := h.resolve_left (by omega)
    have h4 : ((U >>> (20004 - 64 * (q + 1))) % 2 ^ 64).testBit (63 - b) = U.testBit (20001 - n) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight]
      congr 1; omega
    rw [← h4, h3, hq, tm_block 6 q b (by omega), ← tmf_eq 9 q (by omega), ← tmf_eq 6 b (by omega)]
    cases tmf 9 q
    · rw [if_neg (by decide), (check_B b hb).1, Bool.false_xor]
    · rw [if_pos rfl, (check_B b hb).2, Bool.true_xor]

set_option maxRecDepth 100000 in
private lemma check_rows : allR (fun k => Nat.ble 100 k ||
    (U >>> (29903 - 100 * k)) % 2 ^ 100 == rows.getD k 0) 7 0 = true := by
  decide +kernel

private lemma check_term : U.testBit 20002 = decide (listed 10000 = 1) := by decide +kernel

private lemma head_bits (n : ℕ) (hn : n < 10001) : U.testBit (30002 - n) = decide (listed n = 1) := by
  by_cases h1 : n = 10000
  · subst h1; exact check_term
  · have h := allR_sound _ 7 0 check_rows (n / 100) (by omega)
    rw [zero_add, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rw [listed, ← h.resolve_left (by omega), ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_mod_two_pow,
      decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight]
    congr 1; omega

set_option maxRecDepth 100000 in
private lemma check_dead : allR (fun n => Nat.ble 10001 n || (U >>> (30002 - n)) % 2 == 0 ||
    dead 4 (U >>> (30002 - n) - 1) (n + 1)) 14 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma check_periods : allR (fun L => Nat.ble L 0 || Nat.ble 10002 L ||
    okPeriod (U >>> (20002 - 2 * L)) (10001 + 2 * L) L) 14 0 = true := by
  decide +kernel

/-! ### The word `u` -/

/-- The listed terms, followed by the Thue-Morse word from its letter number 2 on. -/
private def u (n : ℕ) : Fin 2 :=
  if n < 10001 then (if listed n = 1 then 1 else 0) else if tm (n - 9999) then 1 else 0

private lemma dec_ite (p : Prop) [Decidable p] : decide ((if p then (1 : Fin 2) else 0) = 1) = decide p := by
  split_ifs with h <;> simp [h]

private lemma u_head {n : ℕ} (h : n < 10001) : decide (u n = 1) = decide (listed n = 1) := by
  rw [u, if_pos h, dec_ite]

private lemma u_tail {n : ℕ} (h : 10001 ≤ n) : decide (u n = 1) = tm (n - 9999) := by
  rw [u, if_neg (by omega), dec_ite, Bool.decide_eq_true]

private lemma spells_u : Spells U 30003 u := by
  intro j hj
  by_cases h : 30003 - 1 - j < 10001
  · rw [u_head h, ← head_bits _ h]
    congr 1; omega
  · rw [u_tail (by omega), show 30003 - 1 - j - 9999 = 20001 - j + 2 by omega, ← tail_bits _ (by omega)]
    congr 1; omega

private lemma spells_prefix {k : ℕ} (hk : k ≤ 30003) : Spells (U >>> (30003 - k)) k u := by
  intro j hj
  rw [Nat.testBit_shiftRight, spells_u _ (by omega)]
  congr 3; omega

private lemma cubeFree_u : CubeFree u := by
  intro i L hL h
  by_cases h1 : 10001 < i + L
  · refine tm_overlap L hL (i + L - 1 - 9999) fun j hj => ?_
    have h2 := h (L - 1 + j) (by omega)
    have h3 := u_tail (n := i + (L - 1 + j)) (by omega)
    have h4 := u_tail (n := i + (L - 1 + j) + L) (by omega)
    rw [show i + L - 1 - 9999 + j = i + (L - 1 + j) - 9999 by omega,
      show i + (L - 1 + j) - 9999 + L = i + (L - 1 + j) + L - 9999 by omega, ← h3, ← h4, h2]
  · have h2 := allR_sound _ 14 0 check_periods L (by omega)
    rw [zero_add, Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h2
    have h3 := h2.resolve_left (by omega)
    have h4 := spells_prefix (k := 10001 + 2 * L) (by omega)
    rw [show 30003 - (10001 + 2 * L) = 20002 - 2 * L by omega] at h4
    rw [okPeriod_sound h4 hL (by omega) h] at h3
    exact absurd h3 (by decide)

private lemma agree {w : ℕ → Fin 2} (hw : IsEarliest w) (n : ℕ) (hn : n ≤ 10001) : ∀ i < n, w i = u i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have ih := ih (by omega)
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · exact ih i h
    · rw [show i = n by omega]
      rcases fin_cases2 (w n) with h1 | h1 <;> rcases fin_cases2 (u n) with h2 | h2
      · rw [h1, h2]
      · exfalso
        have h3 := allR_sound _ 14 0 check_dead n (by omega)
        rw [zero_add, Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h3
        have h4 := spells_prefix (k := n + 1) (by omega)
        rw [show 30003 - (n + 1) = 30002 - n by omega] at h4
        generalize U >>> (30002 - n) = x at h3 h4
        have h5 : x % 2 = 1 := by
          have := h4 0 (by omega)
          rw [show n + 1 - 1 - 0 = n by omega, h2, Nat.testBit_zero] at this
          simpa using this
        have h6 : Spells (x - 1) (n + 1) w := by
          intro j hj
          cases j with
          | zero => rw [show n + 1 - 1 - 0 = n by omega, h1, Nat.testBit_zero, show (x - 1) % 2 = 0 by omega]; decide
          | succ j =>
            have h7 := h4 (j + 1) hj
            have h9 : (x - 1) / 2 = x / 2 := by omega
            rw [Nat.testBit_succ] at h7 ⊢
            rw [h9, h7, ih (n + 1 - 1 - (j + 1)) (by omega)]
        have h8 := h3.resolve_left (by omega)
        rw [dead_sound hw.1 4 h6] at h8
        exact absurd h8 (by decide)
      · exfalso
        have h3 : Before u w := ⟨n, fun i hi => (ih i hi).symm, by rw [h1, h2]; decide⟩
        refine before_asymm h3 (hw.2 u cubeFree_u ?_)
        rintro h4
        rw [h4, h1] at h2
        exact absurd h2 (by decide)
      · rw [h1, h2]

private lemma all_parts :
    (∃! w : ℕ → Fin 2, IsEarliest w) ∧
    ∀ w : ℕ → Fin 2, IsEarliest w → ∀ n ≤ 10000, (w n : ℕ) = listed n := by
  constructor
  · obtain ⟨w, hw⟩ := exists_earliest u cubeFree_u
    exact ⟨w, hw, fun v hv => earliest_unique hv hw⟩
  · intro w hw n hn
    rw [agree hw 10001 le_rfl n (by omega), u, if_pos (by omega)]
    have h : listed n < 2 := Nat.mod_lt _ (by norm_num)
    split_ifs with h1
    · rw [h1]; rfl
    · rw [show listed n = 0 by omega]; rfl

end OMA.S_oeis_a282317_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a282317_c2.main :=
  OMA.S_oeis_a282317_c2.all_parts
