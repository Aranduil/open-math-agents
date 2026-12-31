import OMAStatements.S_oeis_a257744

open OMA.S_oeis_a257744

private lemma tail {k steps i : ℕ} (h : a257743 k (steps + 1)) (hi : i ≤ steps) :
    a257743 ((oddStep^[i]) (oddPart k)) (steps - i + 1) := by
  have norm {n : ℕ} (hn : 0 < n) : 0 < oddPart n ∧ oddPart (oddPart n) = oddPart n := by
    have hd : ¬ 2 ∣ oddPart n := Nat.not_dvd_divMaxPow (by decide) hn.ne'
    exact ⟨Nat.pos_of_ne_zero fun hz => hd (by simp [hz]), by
      change (Nat.maxPowDvdDiv 2 (oddPart n)).2 = oddPart n; rw [Nat.maxPowDvdDiv_of_not_dvd hd]⟩
  obtain ⟨hk, m, hm, hit⟩ := h
  have : m = steps := by omega
  subst m
  have ho : 0 < (oddStep^[i]) (oddPart k) ∧ oddPart ((oddStep^[i]) (oddPart k)) = (oddStep^[i]) (oddPart k) := by
    cases i with
    | zero => exact norm hk
    | succ i => rw [Function.iterate_succ_apply']; exact norm (by omega)
  refine ⟨ho.1, steps - i, rfl, ?_⟩
  rw [ho.2]
  exact ⟨by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]; exact hit.1,
    fun j hj => by rw [← Function.iterate_add_apply]; exact hit.2 (j + i) (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a257744.main := by
  classical
  intro unbounded
  have ex {n : ℕ} (h : ∃ k, a257743 k n) : ∃ k, a257744 n k :=
    ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩
  have allTerms (n : ℕ) (hn : 0 < n) : ∃ k, a257744 n k := by
    obtain ⟨seed, l, hl, hs⟩ := unbounded n hn
    obtain ⟨s, rfl⟩ : ∃ s, l = s + 1 := ⟨l - 1, by omega⟩
    have ht := tail hs (i := s + 1 - n) (by omega)
    rw [show s - (s + 1 - n) + 1 = n by omega] at ht
    exact ex ⟨_, ht⟩
  have chain (k N : ℕ) (hN : 10 ^ 9 < N) (hk : a257743 k (N + 1)) (i : ℕ) (hi : i ≤ N - 10 ^ 9 + 1) :
      a257743 ((oddStep^[i]) (oddPart k)) (N - i + 1) := tail hk (by omega)
  obtain ⟨seed, l, hl, hs⟩ := unbounded (10 ^ 9 + 1) (by omega)
  obtain ⟨N, rfl⟩ : ∃ N, l = N + 1 := ⟨l - 1, by omega⟩
  have ht := chain seed N (by omega) hs (N - 10 ^ 9 + 1) le_rfl
  rw [show N - (N - 10 ^ 9 + 1) + 1 = 10 ^ 9 by omega] at ht
  exact ⟨allTerms, chain, ⟨_, ht⟩, ex ⟨_, ht⟩⟩
