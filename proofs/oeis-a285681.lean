import OMAStatements.S_oeis_a285681
import Mathlib

-- Both fourth iterates start with 0100. Inspecting a block and this
-- common prefix of its successor rules out both 11 and 10101.
namespace OMA.P285681

open OMA.S_oeis_a285681

lemma sig_append (u v : List ℕ) : sig (u ++ v) = sig u ++ sig v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [sig, ih]

lemma sig_prefix {u v : List ℕ} (h : u <+: v) : sig u <+: sig v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨sig t, (sig_append u t).symm⟩

lemma fib_prefix (n : ℕ) : fib n <+: fib (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih => exact sig_prefix ih

lemma fib_prefix_le {i K : ℕ} (h : i ≤ K) : fib i <+: fib K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (fib_prefix K)

lemma sig_cons_head (x : ℕ) (t : List ℕ) : ∃ r, sig (x :: t) = 0 :: r := by
  cases x <;> exact ⟨_, rfl⟩

lemma fib_head (n : ℕ) : ∃ t, fib n = 0 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    show ∃ r, sig (fib n) = 0 :: r
    rw [ht]; exact sig_cons_head 0 t

lemma length_sig_ge (u : List ℕ) : u.length ≤ (sig u).length := by
  induction u with
  | nil => simp [sig]
  | cons x t ih => cases x <;> simp [sig] <;> omega

lemma length_fib (n : ℕ) : n + 1 ≤ (fib n).length := by
  induction n with
  | zero => simp [fib]
  | succ n ih =>
    show n + 2 ≤ (sig (fib n)).length
    obtain ⟨t, ht⟩ := fib_head n
    rw [ht] at ih ⊢
    have := length_sig_ge t
    simp [sig] at ih ⊢
    omega

lemma fw_eq {i K : ℕ} (h : i < K) : fw i = (fib K).getD i 0 := by
  unfold fw
  obtain ⟨t, ht⟩ := fib_prefix_le (show i + 1 ≤ K by omega)
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rw [← ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

def rule (x y z v : ℕ) := x=0 ∨ (x=1 ∧ y=0 ∧ (z=1 → v=0))

lemma window (u : List ℕ) (j : ℕ) :
    let s := sig (sig (sig (sig u)))
    rule (s.getD j 0) (s.getD (j+1) 0) (s.getD (j+2) 0) (s.getD (j+4) 0) := by
  induction u generalizing j with
  | nil => simp [sig,rule,List.getD_eq_getElem?_getD]
  | cons x u ih =>
    have a : let s := sig (sig (sig (sig u)))
             s.getD 0 0=0 ∧ s.getD 2 0=0 ∧ s.getD 3 0=0 := by
      rcases u with _|⟨(_|_),_⟩ <;> exact ⟨rfl,rfl,rfl⟩
    simp only [List.getD_eq_getElem?_getD] at a
    cases x with
    | zero =>
      rcases j with _|_|_|_|_|_|_|_|j
      all_goals try exact ih j
      all_goals simp [sig,rule,List.getD_cons_succ,a.1,a.2.1,a.2.2]
    | succ =>
      rcases j with _|_|_|_|_|j
      all_goals try exact ih j
      all_goals simp [sig,rule,List.getD_cons_succ,a.1,a.2.1,a.2.2]

lemma next_zero (k : ℕ) (hk : w k ≠ 0) : w (k+1) = 0 := by
  have h (p : ℕ) : rule (fw p) (fw (p+1)) (fw (p+2)) (fw (p+4)) := by
    rw [fw_eq (K:=p+5) (by omega),fw_eq (K:=p+5) (by omega),fw_eq (K:=p+5) (by omega),
        fw_eq (K:=p+5) (by omega)]
    exact window (fib (p+1)) p
  have e := h (pos k)
  unfold rule at e
  unfold w at hk ⊢
  rw [pos]
  grind

lemma infinite_zeros : {k | w k = 0}.Infinite := by
  refine Set.infinite_of_not_bddAbove (fun ⟨B, hB⟩ => ?_)
  by_cases h : w (B + 1) = 0
  · have := hB h; omega
  · have := hB (show w (B + 2) = 0 from next_zero (B + 1) h); omega

lemma nth_succ (j : ℕ) :
    Nat.nth (fun k => w k = 0) (j + 1) = Nat.nth (fun k => w k = 0) j + 1 ∨
      Nat.nth (fun k => w k = 0) (j + 1) = Nat.nth (fun k => w k = 0) j + 2 := by
  have hinf := infinite_zeros
  set z := Nat.nth (fun k => w k = 0) j with hz
  have hpz : w z = 0 := Nat.nth_mem_of_infinite hinf j
  have hc : Nat.count (fun k => w k = 0) z = j := Nat.count_nth_of_infinite hinf j
  have hc1 : Nat.count (fun k => w k = 0) (z + 1) = j + 1 := by
    rw [Nat.count_succ, hc, if_pos hpz]
  by_cases h1 : w (z + 1) = 0
  · left
    have := Nat.nth_count (p := fun k => w k = 0) h1
    rwa [hc1] at this
  · right
    have h2 : w (z + 2) = 0 := next_zero (z + 1) h1
    have hc2 : Nat.count (fun k => w k = 0) (z + 2) = j + 1 := by
      rw [Nat.count_succ, hc1, if_neg h1]
    have := Nat.nth_count (p := fun k => w k = 0) h2
    rwa [hc2] at this

lemma slopes : 1 / t + 1 / u + 1 / v = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 1 / t = (15 - Real.sqrt 5) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold t
    linear_combination (-1 / 220 : ℝ) * hs
  have hu : 1 / u = (4 - Real.sqrt 5) / 11 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold u
    linear_combination (-1 / 11 : ℝ) * hs
  have hv : 1 / v = (3 * Real.sqrt 5 - 1) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold v
    linear_combination (9 / 44 : ℝ) * hs
  rw [ht, hu, hv]; ring

end OMA.P285681

open OMA.S_oeis_a285681 OMA.P285681 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285681.main := by
  refine ⟨slopes, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  unfold a
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rcases nth_succ j with h | h <;> omega
