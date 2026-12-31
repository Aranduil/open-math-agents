import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
A prime q ≤ k forces any prime-free suffix of k! to have length at most k-q.
For each even k in (600,1200], the product of the integers from q+1 to k
fails the divisibility test for 25!, and also for 23! when 23 divides k-1.
These two tests cover every prime p > 19 dividing k-1.
-/

namespace OMA.A034878Band

-- Searching odd candidates is enough. The certificate checks the returned
-- value directly, so no correctness property of the search is needed.
private def seek : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n.minFac == n then n else seek fuel (n - 2)

private def check (k : ℕ) : Bool :=
  let q := seek 10 (k - 1)
  let v := k.descFactorial (k - q)
  decide (2 ≤ q ∧ q.minFac = q ∧ q ≤ k ∧ ¬ (25 : ℕ).factorial ∣ v) &&
    decide (23 ∣ k - 1 → ¬ (23 : ℕ).factorial ∣ v)

private theorem checked : (List.range 300).all (fun i => check (602 + 2 * i)) = true := by
  decide +kernel

private lemma obstruction (k : ℕ) (hl : 600 < k) (hu : k ≤ 1200) (he : 2 ∣ k) :
    ∃ q : ℕ, q.Prime ∧ q ≤ k ∧ ¬ (25 : ℕ).factorial ∣ k.descFactorial (k - q) ∧
      (23 ∣ k - 1 → ¬ (23 : ℕ).factorial ∣ k.descFactorial (k - q)) := by
  let i := k / 2 - 301
  have hi : i < 300 := by dsimp [i]; omega
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  rw [show 602 + 2 * i = k by dsimp [i]; omega] at h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hmin, hle, h25⟩, h23⟩ := h
  exact ⟨_, Nat.prime_def_minFac.mpr ⟨hq, hmin⟩, hle, h25, h23⟩

private lemma prime_cases (p : ℕ) (hp : p.Prime) (h : 19 < p) : p = 23 ∨ 25 ≤ p := by
  by_cases h25 : 25 ≤ p
  · exact Or.inr h25
  left
  have hu : p ≤ 24 := by omega
  interval_cases p <;> first | rfl | exact absurd hp (by decide)

end OMA.A034878Band

open OMA.A034878Band in
theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k d p m hl hu _ he _ _ hgap hp hp19 hdiv _ hpm _ hprod
  obtain ⟨q, hq, hqk, h25, h23⟩ := obstruction k hl hu he
  have hlen : d ≤ k - q := by
    by_contra! hd
    have hpos := hq.pos
    exact hgap q (by omega) hqk hq
  obtain ⟨l, hlst⟩ := hprod
  have htail : p.factorial ∣ k.descFactorial (k - q) := by
    calc
      p.factorial ∣ m.factorial := Nat.factorial_dvd_factorial hpm
      _ ∣ k.descFactorial d := ⟨(l.map Nat.factorial).prod, hlst⟩
      _ ∣ k.descFactorial (k - q) := by
        rw [← Nat.descFactorial_mul_descFactorial (n := k) hlen]
        exact dvd_mul_left _ _
  exfalso
  rcases prime_cases p hp hp19 with rfl | hbig
  · exact h23 hdiv htail
  · exact h25 ((Nat.factorial_dvd_factorial hbig).trans htail)
