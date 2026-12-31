import OMAStatements.S_oeis_a167276_c2

-- Reduction oeis-a167276-c2.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A167276

/-!
The line (x,y,p) = (72n+29,96n+37,120n+47) lies on x²+y²=p²+1.
Its coordinates are 5, 5 and 7 modulo 8, so none can be a square.
On the scale X=10^k, sieve all three coordinates at B=6·3^k.
A composite coordinate surviving the sieve has two distinct prime
factors. Counting each such coordinate separately gives an upper
bound on the number of discarded triples. Both estimates are open.
-/

namespace OMA.R_oeis_a167276_c2_R1

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

/-- Simultaneous sieve lower bound on arbitrarily large scales. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let F : Finset (ℕ × ℕ) := {(72,29), (96,37), (120,47)}
    let S := (Ico (10 ^ k) (2 * 10 ^ k)).filter fun n : ℕ =>
      ∀ f ∈ F, 6 * 3 ^ k ≤ (f.1 * n + f.2).minFac
    3 * 10 ^ k < 2 * k ^ 3 * #S

/-- Upper bound on the sum of the three counts of large semiprime coordinates. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let F : Finset (ℕ × ℕ) := {(72,29), (96,37), (120,47)}
    let S := (Ico (10 ^ k) (2 * 10 ^ k)).filter fun n : ℕ =>
      ∀ f ∈ F, 6 * 3 ^ k ≤ (f.1 * n + f.2).minFac
    2 * k ^ 3 * (∑ f ∈ F, #(S.filter fun n =>
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 6 * 3 ^ k ≤ r ∧ r < s ∧ f.1 * n + f.2 = r * s))
      ≤ 3 * 10 ^ k

lemma cube_bound (k n : ℕ) (hk : 1 ≤ k) (hn : n < 2 * 10 ^ k) :
    120 * n + 47 < (6 * 3 ^ k) ^ 3 := by
  have h : 240 * 10 ^ k ≤ (6 * 3 ^ k) ^ 3 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 3, pow_mul]
    cases k with
    | zero => omega
    | succ j =>
      rw [pow_succ, pow_succ (3 ^ 3)]
      have hv := Nat.pow_le_pow_left (by decide : 10 ≤ 27) j
      norm_num
      omega
  omega

lemma nonsquare (q : ℕ) : q ^ 2 % 8 ≠ 5 ∧ q ^ 2 % 8 ≠ 7 := by
  rw [Nat.pow_mod]
  have : q % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases q % 8 <;> decide

lemma exception {m B : ℕ} (hm : 1 < m) (hr : B ≤ m.minFac) (hu : m < B ^ 3)
    (hmod : m % 8 = 5 ∨ m % 8 = 7) (hc : ¬m.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ B ≤ r ∧ r < s ∧ m = r * s := by
  obtain ⟨s, hs, hle, he⟩ := semiprime_of_rough_composite hm hc
    (hu.trans_le (Nat.pow_le_pow_left hr 3))
  refine ⟨_, s, Nat.minFac_prime (by omega), hs, hr, hle.lt_of_ne ?_, he⟩
  intro h
  rw [h, ← pow_two] at he
  rw [he] at hmod
  exact hmod.elim (nonsquare s).1 (nonsquare s).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167276_c2.main := by
  rintro lower ⟨K, upper⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hmany⟩ := lower (max 1 (max K N))
  have hfew := upper k (by omega)
  let F : Finset (ℕ × ℕ) := {(72,29), (96,37), (120,47)}
  let S := (Ico (10 ^ k) (2 * 10 ^ k)).filter fun n : ℕ =>
    ∀ f ∈ F, 6 * 3 ^ k ≤ (f.1 * n + f.2).minFac
  let E (f : ℕ × ℕ) := S.filter fun n =>
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 6 * 3 ^ k ≤ r ∧ r < s ∧ f.1 * n + f.2 = r * s
  change 3 * 10 ^ k < 2 * k ^ 3 * #S at hmany
  change 2 * k ^ 3 * (∑ f ∈ F, #(E f)) ≤ 3 * 10 ^ k at hfew
  have hnsub : ¬S ⊆ F.biUnion E := by
    intro h
    have hle : #S ≤ ∑ f ∈ F, #(E f) := (card_le_card h).trans card_biUnion_le
    exact hmany.not_ge ((Nat.mul_le_mul_left _ hle).trans hfew)
  obtain ⟨n, hn, hgood⟩ := not_subset.mp hnsub
  obtain ⟨hi, hr⟩ := mem_filter.mp hn
  have hcube := cube_bound k n (by omega) (mem_Ico.mp hi).2
  have prime (f : ℕ × ℕ) (hf : f ∈ F) : (f.1 * n + f.2).Prime := by
    by_contra hc
    apply hgood
    refine mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hn, ?_⟩⟩
    apply exception _ (hr f hf) _ _ hc
    all_goals
      simp only [F, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> dsimp <;> omega
  have hN := (show N ≤ k by omega).trans_lt
    ((show k < 10 ^ k from Nat.lt_pow_self (by decide)).trans_le (mem_Ico.mp hi).1)
  exact ⟨120*n+47, ⟨prime (120,47) (by simp [F]), 72*n+29, 96*n+37,
    prime (72,29) (by simp [F]), prime (96,37) (by simp [F]), by ring⟩, by omega⟩

end OMA.R_oeis_a167276_c2_R1
