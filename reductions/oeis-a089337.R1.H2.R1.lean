import OMAReductions.R_oeis_a089337_R1

-- Reduction oeis-a089337.R1.H2.R1 of step oeis-a089337.R1.H2
-- Credit: @djinyus
-- Source: https://oeis.org/A089337 (Amarnath Murthy)
-- Uses term_properties and eventually_above from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2bd826bbbe72a7d3455b800edf822bf7ef312221/reductions/oeis-a089337.R1.lean (via LTS Wiki)

namespace OMA.R_oeis_a089337_R1_H2_R1

open OMA.S_oeis_a089337
open OMA.R_oeis_a089337_R1 (term_properties eventually_above)

/- Write x_i = a (i + 1). Consider the least palindrome v that divides a term
but never occurs. Every proper palindromic divisor of v must occur. There are
only finitely many visits to divisors or multiples of v, since each forces
the following term to be at most v. At the last such visit every proper
palindromic divisor has already occurred. We need returns only for the two
local configurations below. -/

/-- The walk comes from outside the divisors and multiples of v, rises to a
multiple of v, then drops to an incomparable divisor below v. All proper
palindromic divisors of v have already appeared.
Example with v = 3003 at a(59): 80808, 888888, 858, then 6006. -/
def H1 : Prop :=
  ∀ v i : ℕ, 0 < v → isPal v → v ∉ hist i →
    (∀ d : ℕ, 0 < d → isPal d → d ∣ v → d < v → d ∈ hist i) →
    0 < i → a i ∣ a (i + 1) → ¬ a i ∣ v → ¬ v ∣ a i →
    v ∣ a (i + 1) → a (i + 2) ∣ a (i + 1) → a (i + 2) < v → ¬ a (i + 2) ∣ v →
    ∃ j : ℕ, i < j ∧ v ∣ a (j + 1)

/-- After a visit to a multiple of v, the walk uses the last remaining
proper palindromic divisor of v and rises to a multiple of that divisor
which is below v but does not divide v.
Example with v = 33 at a(15): 3993, 3, 6, then 66. -/
def H2 : Prop :=
  ∀ v i : ℕ, 0 < v → isPal v → v ∉ hist i →
    (∀ d : ℕ, 0 < d → isPal d → d ∣ v → d < v → d ∈ hist i) →
    (∃ k : ℕ, k < i ∧ v ∣ a (k + 1)) →
    a (i + 1) ∣ v → a (i + 1) ∣ a (i + 2) → a (i + 2) < v → ¬ a (i + 2) ∣ v →
    ∃ j : ℕ, i < j ∧ v ∣ a (j + 1)

lemma in_history {v i : ℕ} : v ∈ hist i ↔ ∃ k ≤ i, a (k + 1) = v := by
  induction i with
  | zero => simp [a, hist, eq_comm]
  | succ i ih =>
    have step : a (i + 2) = next (hist i) := by simp [a, hist]
    rw [hist, List.mem_cons, ih, ← step]
    constructor
    · rintro (rfl | ⟨k, hk, he⟩)
      · exact ⟨i + 1, le_rfl, rfl⟩
      · exact ⟨k, by omega, he⟩
    · rintro ⟨k, hk, he⟩
      rcases eq_or_lt_of_le hk with rfl | hl
      · exact Or.inl he.symm
      · exact Or.inr ⟨k, by omega, he⟩

/-- Each step follows divisibility. Any unused comparable palindrome
bounds the chosen value from above, even if it is a multiple and a
divisor takes priority. -/
private lemma greedy (i : ℕ) :
    (a (i + 2) ∣ a (i + 1) ∨ a (i + 1) ∣ a (i + 2)) ∧
    ∀ v : ℕ, 0 < v → isPal v → v ∉ hist i →
      (v ∣ a (i + 1) ∨ a (i + 1) ∣ v) → a (i + 2) ≤ v := by
  have hp := (term_properties i).1
  have step : a (i + 2) = next (hist i) := by simp [a, hist]
  cases hh : hist i with
  | nil => simp [a, hh] at hp
  | cons x xs =>
    have hx : a (i + 1) = x := by simp [a, hh]
    rw [hx] at hp
    rw [hh] at step
    rw [hx, step]
    let ds := x.divisors.filter (fun d => isPal d ∧ d ∉ x :: xs)
    have mem {v : ℕ} (pal : isPal v) (fresh : v ∉ x :: xs) (hd : v ∣ x) : v ∈ ds :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hp.ne'⟩, pal, fresh⟩
    by_cases h : ds.Nonempty
    · have he : next (x :: xs) = ds.min' h := by
        change (if hw : ds.Nonempty then ds.min' hw else _) = _
        rw [dif_pos h]
      rw [he]
      have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (ds.min'_mem h)).1
      refine ⟨Or.inl hd, ?_⟩
      intro v hv pal fresh rel
      rcases rel with h₁ | h₂
      · exact ds.min'_le v (mem pal fresh h₁)
      · exact (Nat.le_of_dvd hp hd).trans (Nat.le_of_dvd hv h₂)
    · let ms : Set ℕ := {m | x ∣ m ∧ 0 < m ∧ isPal m ∧ m ∉ x :: xs}
      have he : next (x :: xs) = sInf ms := by
        change (if hw : ds.Nonempty then ds.min' hw else _) = _
        rw [dif_neg h]
      rw [he]
      constructor
      · right
        by_cases hm : ms.Nonempty
        · exact (Nat.sInf_mem hm).1
        · rw [Set.not_nonempty_iff_eq_empty.mp hm, Nat.sInf_empty]
          exact dvd_zero _
      · intro v hv pal fresh rel
        rcases rel with h₁ | h₂
        · exact (h ⟨v, mem pal fresh h₁⟩).elim
        · exact Nat.sInf_le (show v ∈ ms from ⟨h₂, hv, pal, fresh⟩)

private lemma last_visit {v : ℕ} (hv : 0 < v) (pal : isPal v)
    (miss : ∀ i, v ∉ hist i) (hit : ∃ k, v ∣ a (k + 1)) :
    ∃ i : ℕ, (v ∣ a (i + 1) ∨ a (i + 1) ∣ v) ∧
      ∀ j : ℕ, (v ∣ a (j + 1) ∨ a (j + 1) ∣ v) → j ≤ i := by
  classical
  obtain ⟨b, hb⟩ := eventually_above v
  let visits := (Finset.range b).filter (fun j => v ∣ a (j + 1) ∨ a (j + 1) ∣ v)
  have incl (j : ℕ) (r : v ∣ a (j + 1) ∨ a (j + 1) ∣ v) : j ∈ visits := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, r⟩
    exact lt_of_not_ge fun h => ((greedy j).2 v hv pal (miss j) r).not_gt (hb j h)
  obtain ⟨k, hk⟩ := hit
  have ne : visits.Nonempty := ⟨k, incl k (.inl hk)⟩
  exact ⟨visits.max' ne, (Finset.mem_filter.mp (visits.max'_mem ne)).2,
    fun j r => visits.le_max' j (incl j r)⟩

private lemma downward (down : H1) (up : H2) (m : ℕ) (hm : 0 < m) (pm : isPal m)
    (entry : ∃ k, m ∣ a (k + 1)) : ∃ k, a (k + 1) = m := by
  classical
  by_contra never
  let Bad := fun v : ℕ => 0 < v ∧ isPal v ∧ (∃ k : ℕ, v ∣ a (k + 1)) ∧ ¬ ∃ k : ℕ, a (k + 1) = v
  have hex : ∃ v, Bad v := ⟨m, hm, pm, entry, never⟩
  let v := Nat.find hex
  obtain ⟨hv, pal, ⟨k, hk⟩, absent⟩ := (show Bad v from Nat.find_spec hex)
  have miss (t : ℕ) : v ∉ hist t := by
    intro ht
    obtain ⟨j, _, hj⟩ := in_history.mp ht
    exact absent ⟨j, hj⟩
  obtain ⟨i, rel, last⟩ := last_visit hv pal miss ⟨k, hk⟩
  have used (d : ℕ) (hd : 0 < d) (pd : isPal d) (hdv : d ∣ v) (hlt : d < v) : d ∈ hist i := by
    have hexD : ∃ j, a (j + 1) = d := by
      by_contra hn
      exact Nat.find_min hex hlt ⟨hd, pd, ⟨k, hdv.trans hk⟩, hn⟩
    obtain ⟨j, hj⟩ := hexD
    exact in_history.mpr ⟨j, last j (.inr (by rw [hj]; exact hdv)), hj⟩
  have small := (greedy i).2 v hv pal (miss i) rel
  have lt : a (i + 2) < v := lt_of_le_of_ne small (fun he => absent ⟨i + 1, he⟩)
  have nd : ¬ a (i + 2) ∣ v := fun hd => (Nat.not_succ_le_self i) (last (i + 1) (.inr hd))
  have done : (∃ j : ℕ, i < j ∧ v ∣ a (j + 1)) → False := by
    rintro ⟨j, hj, dv⟩
    exact hj.not_ge (last j (.inl dv))
  rcases rel with mult | div
  · have big : v < a (i + 1) := lt_of_le_of_ne (Nat.le_of_dvd (term_properties i).1 mult)
      (fun h => absent ⟨i, h.symm⟩)
    have drop : a (i + 2) ∣ a (i + 1) := (greedy i).1.resolve_right (fun hd =>
       (Nat.le_of_dvd (term_properties (i + 1)).1 hd).not_gt (lt.trans big))
    cases i with
    | zero => change v < 1 at big; omega
    | succ t =>
      have out : ¬ (v ∣ a (t + 1) ∨ a (t + 1) ∣ v) :=
        fun h => big.not_ge ((greedy t).2 v hv pal (miss t) h)
      have rise : a (t + 1) ∣ a (t + 2) :=
        (greedy t).1.resolve_left (fun h => out (.inl (mult.trans h)))
      exact done (down v (t + 1) hv pal (miss _) used (by omega) rise (fun h => out (.inr h))
        (fun h => out (.inl h)) mult drop lt nd)
  · have ki : k < i := by
      have le := last k (.inl hk)
      apply lt_of_le_of_ne le
      intro he
      subst k
      exact absent ⟨i, Nat.dvd_antisymm div hk⟩
    have rise := (greedy i).1.resolve_left (fun h => nd (h.trans div))
    exact done (up v i hv pal (miss _) used ⟨k, ki, hk⟩ div rise lt nd)

theorem main : H1 → H2 → OMA.R_oeis_a089337_R1.H2 := by
  intro down up v i hv pal fresh hit _skipped
  obtain ⟨j, hj⟩ := downward down up v hv pal ⟨i, hit⟩
  exact ⟨j, lt_of_not_ge (fun h => fresh (in_history.mpr ⟨j, h, hj⟩)), by rw [hj]⟩

end OMA.R_oeis_a089337_R1_H2_R1
