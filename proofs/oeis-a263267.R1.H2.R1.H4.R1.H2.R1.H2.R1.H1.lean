import OMAReductions.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Every start above 1860 reaches 1834, and 1860 itself does not.
This suffices even without the hypothesis on the earlier common vertex.

The earlier windows of @Wrosoly and @vavo use the two sides of the
divisor hyperbola for an upper bound. We use an exact split at 44 to
evaluate small steps as well. Just 27 bits describe the exceptions to
test before the permanent tail starts.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a263267.R1.H2.R1.H4.R1.H2.R1.H1.lean
-/

namespace DivisorTail
open OMA.S_oeis_a263267
open OMA.R_oeis_a263267_R1

private def count (m : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun k total => total + if m % (k+1) = 0 then 1 else 0)

private lemma count_le (m r : ℕ) : count m r ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    change count m r + (if m % (r+1) = 0 then 1 else 0) ≤ r+1
    split <;> omega

private lemma counted {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (m.divisors.filter (fun d => d ≤ r)).card = count m r := by
  induction r with
  | zero =>
    have e : m.divisors.filter (fun d => d ≤ 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd,h⟩ := Finset.mem_filter.mp hd
      exact (Nat.not_le_of_lt (Nat.pos_of_mem_divisors hd)) h
    rw [e]
    rfl
  | succ r ih =>
    change _ = count m r + (if m % (r+1) = 0 then 1 else 0)
    by_cases h : m % (r+1) = 0
    · have mem : r+1 ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr h, hm.ne'⟩
      have e : m.divisors.filter (fun d => d ≤ r+1) =
          insert (r+1) (m.divisors.filter (fun d => d ≤ r)) := by
        ext d
        simp only [Finset.mem_filter,Finset.mem_insert]
        by_cases hd : d = r+1
        · subst d; simp [mem]
        · simp [hd,show d ≤ r+1 ↔ d ≤ r by omega]
      rw [e,Finset.card_insert_of_notMem (by simp),ih,if_pos h]
    · have e : m.divisors.filter (fun d => d ≤ r+1) =
          m.divisors.filter (fun d => d ≤ r) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd,le⟩
          have ne : d ≠ r+1 := by
            rintro rfl
            exact h (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mem_divisors hd))
          exact ⟨hd, by omega⟩
        · rintro ⟨hd,le⟩
          exact ⟨hd, by omega⟩
      rw [e,ih,if_neg h,Nat.add_zero]

private lemma paired {m : ℕ} (hm : 0 < m) (r : ℕ) :
    m.divisors.card = count m r + count m (m/(r+1)) := by
  rw [← counted hm, ← counted hm]
  rw [← Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d => d ≤ r)]
  apply congrArg (_ + ·)
  apply Finset.card_bij' (fun d _ => m/d) (fun d _ => m/d)
  · intro d hd
    obtain ⟨hd,gt⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),hm.ne'⟩,
      Nat.div_le_div_left (by omega) (by omega)⟩
  · intro d hd
    obtain ⟨hd,le⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),hm.ne'⟩,?_⟩
    have lt : r+1 ≤ m/d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hd),Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp le
    omega
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm.ne'
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm.ne'

private def parent (m : ℕ) := m - (count m 44 + count m (m/45))

private lemma eval {m : ℕ} (hm : 0 < m) : A049820 m = parent m := by
  unfold A049820 parent
  rw [paired hm 44]

-- Bit i marks 1834+i, for 0 ≤ i ≤ 26. Above 1860 all starts qualify.
private def good (m : ℕ) : Bool :=
  decide (1860 < m) || (decide (1834 ≤ m) && Nat.testBit 0x3dd9511 (m-1834))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma bridge : ∀ i : Fin 113, good (1835+i.val) = true →
    good (parent (1835+i.val)) = true := by
  decide +kernel

private lemma above {m : ℕ} (h : 1860 < m) : good m = true := by
  simp [good,h]

private lemma closed {m : ℕ} (hm : 1834 < m) (h : good m = true) :
    good (A049820 m) = true := by
  rw [eval (by omega)]
  by_cases hlarge : 1948 ≤ m
  · apply above
    have a := count_le m 44
    have b := count_le m (m/45)
    unfold parent
    omega
  · have e : 1835 + (m-1835) = m := by omega
    have g := bridge ⟨m-1835,by omega⟩
    change good (1835+(m-1835)) = true → good (parent (1835+(m-1835))) = true at g
    rw [e] at g
    exact g h

private theorem reaches (m : ℕ) (h : good m = true) :
    ∃ j ≤ m, A049820^[j] m = 1834 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have lo : 1834 ≤ m := by
      by_contra! he
      have hh : ¬1860 < m := by omega
      simp [good,hh,he.not_ge] at h
    rcases lo.eq_or_lt with rfl|lt
    · exact ⟨0,by omega,rfl⟩
    · have p := parent_lt (show 0 < m by omega)
      obtain ⟨j,hj,eq⟩ := ih _ p (closed lt h)
      exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,eq]⟩

theorem sharp (k : ℕ) : A049820^[k] 1860 ≠ 1834 := by
  have a : A049820 1860 = 1836 := by rw [eval (by decide)]; decide +kernel
  have b : A049820 1836 = 1812 := by rw [eval (by decide)]; decide +kernel
  have small : ∀ j : ℕ, A049820^[j] 1812 ≤ 1812 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.sub_le _ _).trans ih
  match k with
  | 0 => decide
  | 1 => simpa using (show A049820 1860 ≠ 1834 by omega)
  | j+2 =>
    rw [Function.iterate_succ_apply, a, Function.iterate_succ_apply, b]
    have := small j
    omega

theorem tail (m : ℕ) (hm : 1860 < m) : ∃ j ≤ m, A049820^[j] m = 1834 :=
  reaches m (above hm)
end DivisorTail

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z B _ h _
  exact ⟨1834,1860,by omega,DivisorTail.tail⟩
