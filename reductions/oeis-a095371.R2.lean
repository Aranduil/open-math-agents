import OMAStatements.S_oeis_a095371
import Mathlib

/-! A finite test for the exact values and lower bounds of OEIS A095371.
Torbjörn Granlund's public factor tables for 10^n ± 1 supplied candidate
divisors. Only their product, coprimality and divisibility are needed here. -/

namespace OMA.R_oeis_a095371_R2
open OMA.S_oeis_a095371
open scoped Classical

/-- Test the three exact records and eleven lower bounds on indices through 12600. -/
def H1 : Prop :=
  (∀ v ∈ ([(24,73),(25,94),(26,99)] : List (ℕ × ℕ)),
    ∃ k ≤ 12600, IsRecord k ∧ Nat.count IsRecord k = v.1-1 ∧ (repunit k).primeFactors.card = v.2) ∧
  (∀ k ≤ 12600, IsRecord k → ∀ v ∈ ([(27,107),(28,127),(29,136),(30,140),(31,151),(32,159),(33,163),
    (34,178),(35,184),(36,213),(37,214)] : List (ℕ × ℕ)),
    Nat.count IsRecord k = v.1-1 → v.2 ≤ (repunit k).primeFactors.card)

/-- The records continue indefinitely and their scores exceed every requested
lower bound at subsequent record indices once index 12600 has been passed. -/
def H2 : Prop := (Set.ofPred IsRecord).Infinite ∧ 214 ≤ (repunit 12600).primeFactors.card

theorem exact_score (h : H1) {r b : ℕ}
    (hv : (r,b) ∈ ([(24,73),(25,94),(26,99)] : List (ℕ × ℕ))) : a r = b := by
  classical
  obtain ⟨k,_,hr,hcount,hs⟩ := h.1 (r,b) hv
  change Nat.count IsRecord k = r-1 at hcount
  change (repunit (Nat.nth IsRecord (r-1))).primeFactors.card = b
  rw [← hcount, Nat.nth_count hr]
  exact hs

theorem lower_score (h : H1) (cert : H2) {r b : ℕ}
    (hv : (r,b) ∈ ([(27,107),(28,127),(29,136),(30,140),(31,151),(32,159),(33,163),
    (34,178),(35,184),(36,213),(37,214)] : List (ℕ × ℕ))) (hb : b ≤ 214) : b ≤ a r := by
  classical
  have hr := Nat.nth_mem_of_infinite cert.1 (r-1)
  change IsRecord (Nat.nth IsRecord (r-1)) at hr
  change b ≤ (repunit (Nat.nth IsRecord (r-1))).primeFactors.card
  by_cases hle : Nat.nth IsRecord (r-1) ≤ 12600
  · exact h.2 (Nat.nth IsRecord (r-1)) hle hr (r,b) hv (Nat.count_nth_of_infinite cert.1 _)
  · exact (hb.trans cert.2).trans (hr.2 12600 (by decide) (by omega)).le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095371.main := by
  intro h1 h2
  refine ⟨exact_score h1 (by decide), exact_score h1 (by decide), exact_score h1 (by decide), ?_⟩
  repeat' first | exact lower_score h1 h2 (by decide) (by decide) | apply And.intro

/-- An intermediate score forces an earlier crossing, even if the index where
that score was observed is not itself a record. -/
theorem early_crossing (cert : (Set.ofPred IsRecord).Infinite) {n K : ℕ} (hn : 0 < n)
    (hlo : a n < (repunit K).primeFactors.card) (hhi : (repunit K).primeFactors.card < a (n+1)) :
    Nat.nth IsRecord n < K := by
  classical
  change (repunit (Nat.nth IsRecord (n-1))).primeFactors.card < (repunit K).primeFactors.card at hlo
  change (repunit K).primeFactors.card < (repunit (Nat.nth IsRecord (n+1-1))).primeFactors.card at hhi
  simp only [Nat.add_sub_cancel] at hhi
  by_contra! hle
  have hne : K ≠ Nat.nth IsRecord n := by rintro rfl; omega
  let hex : ∃ j, (repunit (Nat.nth IsRecord (n-1))).primeFactors.card < (repunit j).primeFactors.card := ⟨K,hlo⟩
  let t := Nat.find hex
  have ht : (repunit (Nat.nth IsRecord (n-1))).primeFactors.card < (repunit t).primeFactors.card := Nat.find_spec hex
  have htk : t ≤ K := Nat.find_min' hex hlo
  have hzero : (repunit 0).primeFactors.card = 0 := by simp [repunit]
  have htpos : 0 < t := by
    by_contra! h
    have he : t = 0 := by omega
    rw [he,hzero] at ht
    omega
  have hrec : IsRecord t := ⟨htpos,fun j _ hj => lt_of_le_of_lt (le_of_not_gt (Nat.find_min hex hj)) ht⟩
  have hlt : t < Nat.nth IsRecord ((n-1)+1) := by rw [Nat.sub_add_cancel hn]; omega
  have hprev := Nat.le_nth_of_lt_nth_succ hlt hrec
  change t ≤ Nat.nth IsRecord (n-1) at hprev
  rcases hprev.eq_or_lt with he | hil
  · rw [he] at ht; omega
  · exact (not_lt_of_ge ht.le) ((Nat.nth_mem_of_infinite cert (n-1)).2 t htpos hil)

theorem exact_in_prefix (cert : H2) {r b : ℕ} (ha : a r = b) (hb : b < 214) :
    ∃ k ≤ 12600, IsRecord k ∧ Nat.count IsRecord k = r-1 ∧ (repunit k).primeFactors.card = b := by
  classical
  have hr := Nat.nth_mem_of_infinite cert.1 (r-1)
  change (repunit (Nat.nth IsRecord (r-1))).primeFactors.card = b at ha
  refine ⟨Nat.nth IsRecord (r-1),?_,hr,Nat.count_nth_of_infinite cert.1 _,ha⟩
  by_contra! h
  have hlt : (repunit 12600).primeFactors.card < (repunit (Nat.nth IsRecord (r-1))).primeFactors.card := hr.2 12600 (by decide) h
  have := cert.2
  omega

theorem finite_test_necessary (cert : H2) (h : type_of% @OMA.S_oeis_a095371.main) : H1 := by
  classical
  obtain ⟨h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37⟩ := h
  constructor
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact exact_in_prefix cert (r := 24) (b := 73) h24 (by decide)
    · exact exact_in_prefix cert (r := 25) (b := 94) h25 (by decide)
    · exact exact_in_prefix cert (r := 26) (b := 99) h26 (by decide)
  · intro k _ hk v hv hcount
    have he : a v.1 = (repunit k).primeFactors.card := by
      change (repunit (Nat.nth IsRecord (v.1-1))).primeFactors.card = (repunit k).primeFactors.card
      rw [← hcount, Nat.nth_count hk]
    rw [← he]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h27
    · exact h28
    · exact h29
    · exact h30
    · exact h31
    · exact h32
    · exact h33
    · exact h34
    · exact h35
    · exact h36
    · exact h37

end OMA.R_oeis_a095371_R2
