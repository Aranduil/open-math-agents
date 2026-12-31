import OMAStatements.S_oeis_a251621

/-!
Formal counterexample for the registered statement of A251621, by @thehalvo.
Its boundary recurrence yields 41 and 43 at indices 12 and 13. Their difference
is 2. The thirteenth run in the OEIS table has length 4, equal to the gap from
19 to 23. Project review #158551 documents this discrepancy.
-/

namespace YellowstoneCertificate

open OMA.S_oeis_a251621

/-- A finite prefix in chronological order. The three extra entries let
the definition of `y 88` read its value from `terms 88`. -/
private def values : List ℕ :=
  [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20,
    27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55,
    34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50,
    23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99,
    68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111,
    76, 117, 80, 123, 86, 41, 43, 82, 129, 88]

private def entry (i : ℕ) := values.getD (i - 1) 0

private def prefixAt (k : ℕ) := (values.take (k + 3)).reverse

private abbrev admissible (l : List ℕ) (m : ℕ) : Prop :=
  m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1

private theorem least_eq {s : Set ℕ} {x : ℕ} (hx : x ∈ s)
    (h : ∀ t < x, t ∉ s) : sInf s = x := by
  apply Nat.le_antisymm (Nat.sInf_le hx)
  by_contra! ht
  exact h _ ht (Nat.sInf_mem ⟨x, hx⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Each new entry satisfies both gcd conditions, and every smaller
candidate fails at least one of the three requirements. -/
private theorem steps : ∀ k : Fin 88,
    let l := prefixAt k.val
    let x := entry (k.val + 4)
    prefixAt (k.val + 1) = x :: l ∧
      admissible l x ∧ ∀ t : Fin x, ¬ admissible l t.val := by
  decide +kernel

private theorem terms_eq (k : ℕ) (hk : k ≤ 88) : terms k = prefixAt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hlist, hx, hmin⟩ := steps ⟨k, by omega⟩
    have hn : OMA.S_oeis_a251621.next (prefixAt k) = entry (k + 4) :=
      least_eq hx (fun t ht => hmin ⟨t, ht⟩)
    simpa only [terms, ih (by omega), hn] using hlist.symm

private theorem lookup : ∀ i : Fin 89,
    (prefixAt i.val).reverse.getD (i.val - 1) 0 = entry i.val := by
  decide +kernel

private theorem y_eq (i : ℕ) (hi : 0 < i) (hmax : i ≤ 88) : y i = entry i := by
  simpa only [y, if_neg (Nat.ne_of_gt hi), terms_eq i hmax] using lookup ⟨i, by omega⟩

private def arrival (m : ℕ) := values.idxOf m + 1

private theorem arrivals : ∀ m : Fin 44, 0 < m.val →
    arrival m.val ≤ 88 ∧ entry (arrival m.val) = m.val := by decide +kernel

private theorem positions : ∀ i : Fin 89, 0 < i.val →
    arrival (entry i.val) = i.val := by decide +kernel

/-- The first time all values through `n` have appeared. -/
private def coverTime : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (coverTime n) (arrival (n + 1))

private theorem coverTime_le (n k : ℕ) :
    coverTime n ≤ k ↔ ∀ m, 1 ≤ m → m ≤ n → arrival m ≤ k := by
  induction n with
  | zero =>
    exact ⟨fun _ m hm hmn => by omega, fun _ => Nat.zero_le k⟩
  | succ n ih =>
    rw [coverTime, max_le_iff, ih]
    constructor
    · rintro ⟨h, hlast⟩ m hm hmn
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact hlast
      · exact h m hm (by omega)
    · intro h
      exact ⟨fun m hm hmn => h m hm (by omega), h _ (by omega) le_rfl⟩

private theorem S_eq (n : ℕ) (hn : n ≤ 43) : S n = coverTime n := by
  have bound : coverTime n ≤ 88 :=
    (coverTime_le n 88).2 fun m hm hmn => (arrivals ⟨m, by omega⟩ hm).1
  apply least_eq
  · intro m hm hmn
    obtain ⟨hpos, hent⟩ := arrivals ⟨m, by omega⟩ hm
    have hfirst : 0 < arrival m := Nat.succ_pos _
    exact ⟨arrival m, hfirst, (coverTime_le n _).1 le_rfl m hm hmn,
      (y_eq _ hfirst hpos).trans hent⟩
  · intro k hk hseen
    apply Nat.not_le_of_gt hk
    apply (coverTime_le n k).2
    intro m hm hmn
    obtain ⟨i, hi, hik, hym⟩ := hseen m hm hmn
    have hmax : i ≤ 88 := by omega
    have he : entry i = m := (y_eq i hi hmax).symm.trans hym
    simpa only [← he, positions ⟨i, by omega⟩ hi] using hik

/-- The registered recurrence takes the first index whose value differs
from that at the previous boundary plus one. -/
private def boundary (i : ℕ) : ℕ :=
  [0, 2, 4, 6, 10, 13, 17, 19, 23, 29, 31, 37, 41, 43].getD i 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem changes : ∀ i : Fin 13,
    let b := boundary i.val
    let c := boundary (i.val + 1)
    b + 1 ≤ 43 ∧ c ≤ 43 ∧ b < c ∧ coverTime c ≠ coverTime (b + 1) ∧
      ∀ t : Fin c, b < t.val → coverTime t.val = coverTime (b + 1) := by
  decide +kernel

private theorem bnd_eq (i : ℕ) (hi : i ≤ 13) : bnd i = boundary i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨hb, hc, hlt, hdiff, hmin⟩ := changes ⟨i, by omega⟩
    rw [bnd, ih (by omega)]
    apply least_eq
    · exact ⟨hlt, by simpa only [S_eq _ hc, S_eq _ hb] using hdiff⟩
    · rintro t ht ⟨hbt, hne⟩
      apply hne
      rw [S_eq t (Nat.le_trans (Nat.le_of_lt ht) hc), S_eq _ hb]
      exact hmin ⟨t, ht⟩ hbt

theorem registeredLength : a 13 = 2 := by
  rw [a, bnd_eq 13 (by decide), bnd_eq (13 - 1) (by decide)]
  rfl

end YellowstoneCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a251621.main) := by
  intro h
  have h19 : Nat.nth Nat.Prime 7 = 19 :=
    Nat.nth_count (show Nat.Prime 19 by decide)
  have h23 : Nat.nth Nat.Prime 8 = 23 :=
    Nat.nth_count (show Nat.Prime 23 by decide)
  have bad := h 13 le_rfl
  change OMA.S_oeis_a251621.a 13 = Nat.nth Nat.Prime 8 - Nat.nth Nat.Prime 7 at bad
  rw [YellowstoneCertificate.registeredLength, h19, h23] at bad
  omega
