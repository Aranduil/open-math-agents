import OMAReductions.R_oeis_a288424_R1_H2_R1_H2_R1
import Mathlib

/-!
# Frozen antidiagonal obstructions in the leading column
Credit: @Zihanbubu. Source: https://oeis.org/A288424.
Consider just the prefix before row r. Labels not used in the leading
column so far need distinct future rows. For each label the prefix
already rules out certain rows by antidiagonal attacks. A shortage of
available rows therefore certifies a delay without evaluating any of
those rows. The existence of arbitrarily long obstructions is open.
-/

namespace OMA.R_oeis_a288424_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a288424

private lemma along (r : ℕ) (base : pos (r*(r+1)/2) = (r,0)) (j : ℕ)
    (hj : j ≤ r) : pos (r*(r+1)/2+j) = (r,j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    rw [← Nat.add_assoc, pos, ih (by omega)]
    simp [nextPos, show j < r by omega]

private lemma left_edge (r : ℕ) : pos (r*(r+1)/2) = (r,0) := by
  induction r with
  | zero => rfl
  | succ n ih =>
    have eq : (n+1)*(n+1+1) = n*(n+1)+2*n+2 := by ring
    have line : (n+1)*(n+1+1)/2 = n*(n+1)/2+n+1 := by omega
    rw [line, pos, along n ih n le_rfl]
    simp [nextPos]

private lemma persists (a b : ℕ) (hab : a ≤ b) (e : ℕ × ℕ × ℕ)
    (he : e ∈ st a) : e ∈ st b := by
  induction b, hab using Nat.le_induction with
  | base => exact he
  | succ n h ih => exact List.mem_cons_of_mem _ ih

private lemma upper (l : List (ℕ × ℕ × ℕ)) : ∃ M : ℕ, ∀ e ∈ l, e.2.2 < M := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨M,h⟩ := ih
    refine ⟨M+x.2.2+1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with h' | h'
    · subst e; omega
    · exact lt_of_lt_of_le (h e h') (by omega)

private lemma avoids (r i : ℕ) (hri : r ≤ i) (e : ℕ × ℕ × ℕ)
    (he : e ∈ st (r*(r+1)/2)) (hs : e.1 + e.2.1 = i) : e.2.2 ≠ lead i := by
  let t := i*(i+1)/2
  have ht : e ∈ st t := persists _ t
    (Nat.div_le_div_right (Nat.mul_le_mul hri (Nat.succ_le_succ hri))) e he
  have ln : onLine (e.1, e.2.1) (pos t) := by
    rw [show pos t = (i,0) from left_edge i]
    exact Or.inr (Or.inr (Or.inr hs))
  obtain ⟨M,hM⟩ := upper (st t)
  let G := {m : ℕ | ∀ a ∈ st t, onLine (a.1, a.2.1) (pos t) → a.2.2 ≠ m}
  have good : G.Nonempty := ⟨M, fun a ha _ => ne_of_lt (hM a ha)⟩
  have hh : sInf G ∈ G := Nat.sInf_mem good
  exact hh e ht ln

def H1 : Prop :=
  ∀ (r t : ℕ) (S U : Finset ℕ),
    (∀ m ∈ S, ∀ i < r, lead i ≠ m) →
    (∀ i, r ≤ i → i ≤ t → i ∉ U → ∀ m ∈ S,
      ∃ e ∈ st (r*(r+1)/2), e.1 + e.2.1 = i ∧ e.2.2 = m) →
    (∀ m ∈ S, ∃ i ≤ t, lead i = m) → S.card ≤ U.card

def H2 : Prop :=
  ∀ L : ℕ, ∃ (r : ℕ) (S U : Finset ℕ), U.card < S.card ∧
    (∀ m ∈ S, m ≤ r ∧ ∀ i < r, lead i ≠ m) ∧
    (∀ i, r ≤ i → i ≤ r+L → i ∉ U → ∀ m ∈ S,
      ∃ e ∈ st (r*(r+1)/2), e.1 + e.2.1 = i ∧ e.2.2 = m)

theorem capacity : H1 := by
  intro r t S U unused hit served
  choose! time bound value using served
  apply Finset.card_le_card_of_injOn time
  · intro m hm
    have hi : r ≤ time m := le_of_not_gt fun hn => unused m hm _ hn (value m hm)
    by_contra bad
    obtain ⟨e,he,hs,hv⟩ := hit _ hi (bound m hm) bad m hm
    exact avoids r _ hi e he hs (hv.trans (value m hm).symm)
  · intro x hx y hy eq
    exact (value x hx).symm.trans ((congrArg lead eq).trans (value y hy))

theorem main : H1 → H2 → OMA.R_oeis_a288424_R1_H2_R1_H2_R1.H2 := by
  intro cap obstruction C _
  obtain ⟨r,S,U,gap,old,hit⟩ := obstruction C
  by_contra h
  apply (Nat.not_le_of_lt gap)
  apply cap r (r+C) S U (fun m hm => (old m hm).2) hit
  intro m hm
  by_contra hs
  apply h
  refine ⟨r+C, Or.inr ⟨m, Nat.add_le_add_right (old m hm).1 C, ?_⟩⟩
  exact fun i hi he => hs ⟨i,hi,he⟩

end OMA.R_oeis_a288424_R1_H2_R1_H2_R1_H2_R1
