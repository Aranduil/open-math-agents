import OMAReductions.R_oeis_a287299_R1
import Mathlib
open List (range')
open Finset

namespace A287299H1

open OMA.S_oeis_a287299

def PK : List (ℕ × ℕ) := [(2,2),(2,3),(3,2),(2,4),(5,2),(3,3),(2,5),(7,2),(2,6),(3,4),
  (11,2),(5,3),(2,7),(13,2),(3,5),(2,8),(17,2)]

theorem pk_ok : ∀ q ∈ PK, q.1.Prime ∧ 2 ≤ q.2 := by decide +kernel

def good (n : ℕ) : Bool :=
  PK.any fun q => decide (q.1 ^ q.2 ≤ n ∧ 0 < n - q.1 ^ q.2 ∧ Squarefree (n - q.1 ^ q.2) ∧
    (n - q.1 ^ q.2 = 1 ∨ (n - q.1 ^ q.2).minFac < n - q.1 ^ q.2))

theorem good_spec (n : ℕ) (h : good n = true) : 0 < a n := by
  unfold good at h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  have h := of_decide_eq_true h
  obtain ⟨hp, hk⟩ := pk_ok q hq
  unfold a
  apply card_pos.2
  refine ⟨q.1 ^ q.2, mem_filter.2 ⟨mem_range.2 (by omega), ?_, ?_⟩⟩
  · exact ⟨⟨q.1, q.2, Nat.prime_iff.1 hp, by omega, rfl⟩, Nat.Prime.not_prime_pow hk⟩
  · refine ⟨h.2.1, h.2.2.1, ?_⟩
    intro hpr
    rcases h.2.2.2 with h1 | h1
    · rw [h1] at hpr; exact Nat.not_prime_one hpr
    · rw [hpr.minFac_eq] at h1; exact lt_irrefl _ h1

theorem range_all (lo k : ℕ) (h : (range' lo k).all good = true) (n : ℕ)
    (h1 : lo ≤ n) (h2 : n < lo + k) : good n = true :=
  List.all_eq_true.mp h n (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem ckd1 (ν0 ν1 : _) (h : (range' ν0 ν1).all good = true := by decide +kernel) :
    (range' ν0 ν1).all good = true := h

def c1 := ckd1 109 150
def c2 := ckd1 259 150
def c3 := ckd1 409 150
def c4 := ckd1 559 150
def c5 := ckd1 709 150
def c6 := ckd1 859 142

end A287299H1

theorem OMA.solution : OMA.R_oeis_a287299_R1.H1 := by
  intro n h1 h2
  apply A287299H1.good_spec
  by_cases a : n < 259
  · exact A287299H1.range_all 109 150 A287299H1.c1 n (by omega) (by omega)
  by_cases b : n < 409
  · exact A287299H1.range_all 259 150 A287299H1.c2 n (by omega) (by omega)
  by_cases c : n < 559
  · exact A287299H1.range_all 409 150 A287299H1.c3 n (by omega) (by omega)
  by_cases d : n < 709
  · exact A287299H1.range_all 559 150 A287299H1.c4 n (by omega) (by omega)
  by_cases e : n < 859
  · exact A287299H1.range_all 709 150 A287299H1.c5 n (by omega) (by omega)
  · exact A287299H1.range_all 859 142 A287299H1.c6 n (by omega) (by omega)
