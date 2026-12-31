import OMAReductions.R_Erdos853_erdos_853_parts_i_R1
open Nat Finset Filter

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1.H1 := by
  intro h
  have hinf : (setOf Nat.Prime).Infinite := infinite_setOf_prime
  have hgap : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ k → primeGap n = 2 * k := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨p, hp, hq, hno⟩ := h k hk
      refine ⟨count Nat.Prime p, fun _ => ?_⟩
      have h1 : nth Nat.Prime (count Nat.Prime p) = p := nth_count hp
      have hlt : count Nat.Prime p < count Nat.Prime (p + 2 * k) :=
        count_strict_mono hp (by omega)
      have hle : nth Nat.Prime (count Nat.Prime p + 1) ≤ p + 2 * k := by
        have := nth_monotone hinf (succ_le_of_lt hlt)
        rwa [nth_count hq] at this
      have hgt : p < nth Nat.Prime (count Nat.Prime p + 1) := by
        have := nth_strictMono hinf (lt_succ_self (count Nat.Prime p))
        rwa [h1] at this
      have hpr : (nth Nat.Prime (count Nat.Prime p + 1)).Prime :=
        nth_mem_of_infinite hinf _
      have h2 : nth Nat.Prime (count Nat.Prime p + 1) = p + 2 * k := by
        rcases lt_or_ge (nth Nat.Prime (count Nat.Prime p + 1)) (p + 2 * k) with hlt2 | hge
        · exact absurd hpr (hno _ hgt hlt2)
        · exact le_antisymm hle hge
      unfold primeGap
      rw [h2, h1]
      omega
    · exact ⟨0, fun h1 => absurd h1 hk⟩
  choose n hn using hgap
  rw [tendsto_atTop]
  intro b
  refine eventually_atTop.mpr ⟨(range b).sup n, fun x hx => ?_⟩
  unfold Erdos853.r
  refine le_csInf ?_ ?_
  · refine ⟨2 * ((range (x + 1)).sup primeGap + 1), by omega, by omega, ?_⟩
    rintro ⟨m, hm, hmt⟩
    have : primeGap m ≤ (range (x + 1)).sup primeGap :=
      le_sup (f := primeGap) (mem_range.mpr (lt_succ_of_le hm))
    omega
  · rintro t ⟨ht0, ht2, htn⟩
    by_contra hbt
    have hk1 : 1 ≤ t / 2 := by omega
    have hkb : t / 2 < b := by omega
    apply htn
    refine ⟨n (t / 2), ?_, ?_⟩
    · exact le_trans (le_sup (f := n) (mem_range.mpr hkb)) hx
    · rw [hn (t / 2) hk1]
      omega
