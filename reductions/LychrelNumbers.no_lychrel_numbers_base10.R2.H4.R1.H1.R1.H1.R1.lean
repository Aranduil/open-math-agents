import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1

-- Reduction LychrelNumbers.no_lychrel_numbers_base10.R2.H4.R1.H1.R1.H1.R1 of step LychrelNumbers.no_lychrel_numbers_base10.R2.H4.R1.H1.R1.H1
-- Credit: @sturdy4days

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1_H1_R1

/-
There are 46 multiples of eleven in this interval. All 45 above
7689 reach a palindrome within 20 steps, even without the other
filters. The smallest, 7689, survives all filters and its first two
steps are 17556 and 83127. The theorem residual_iff below proves
that reaching a palindrome from 83127 is exactly the remaining task.

The same tail occurs at the second step from 7059, and from the
palindrome 8778 (Klaus Brockhaus, OEIS A070001).

H1 asks about the raw column sums along that single tail. H2 is
independent of orbits. It treats the carry case by normalizing a
symmetric list of zeros and elevens. These are the digits of a
symmetric zero-one mask multiplied by eleven, before carrying.
-/

open LychrelNumbers Function

def H1 : Prop :=
  ∃ k : ℕ, let l := Nat.digits 10 (lychrelStep^[k] 83127)
           let s := List.zipWith (· + ·) l l.reverse
           (∀ d ∈ s, d < 10) ∨ (∀ d ∈ s, d = 0 ∨ d = 11)

def H2 : Prop :=
  ∀ s : List ℕ, s.reverse = s → s.head? = some 11 →
    (∀ d ∈ s, d = 0 ∨ d = 11) →
    (Nat.digits 10 (Nat.ofDigits 10 s)).reverse = Nat.digits 10 (Nat.ofDigits 10 s)

-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca212424f98dedda7f19b0b4937fa8f9a608f3ca/reductions/LychrelNumbers.no_lychrel_numbers_base10.R2.lean#L152-L199
-- The finite test from R2, with an explicit bound on the hit.
private theorem hit_le (hit : ℕ → Bool) (k n : ℕ)
    (h : Nat.rec hit (fun _ rec x ↦ hit x || rec (lychrelStep x)) k n = true) :
    ∃ j : ℕ, j ≤ k ∧ hit (lychrelStep^[j] n) = true := by
  induction k generalizing n with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    change (hit n || Nat.rec hit (fun _ rec x ↦ hit x || rec (lychrelStep x)) k
      (lychrelStep n)) = true at h
    cases hh : hit n
    · rw [hh, Bool.false_or] at h
      obtain ⟨j, hj, hhit⟩ := ih _ h
      exact ⟨j+1, Nat.succ_le_succ hj, by simpa only [iterate_succ_apply] using hhit⟩
    · exact ⟨0, Nat.zero_le _, hh⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block :
    let hit := fun x ↦ decide (rev10 x = x)
    ∀ q : Fin 45, Nat.rec hit (fun _ rec x ↦ hit x || rec (lychrelStep x)) 20
      (11 * (700 + q.val)) = true := by
  decide +kernel

theorem rest (n : ℕ) (lo : 7689 < n) (hi : n ≤ 8188) (hd : 11 ∣ n) :
    ∃ k : ℕ, k ≤ 20 ∧ IsPalindrome10 (lychrelStep^[k] n) := by
  let q : Fin 45 := ⟨n / 11 - 700, by omega⟩
  have eq : 11 * (700 + q.val) = n := by dsimp [q]; omega
  have t := block q
  rw [eq] at t
  obtain ⟨j, hj, h⟩ := hit_le (fun x ↦ decide (rev10 x = x)) 20 n t
  refine ⟨j, hj, ?_⟩
  unfold IsPalindrome10
  exact of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem minimal :
    ∀ m : ℕ, 0 < m → m < 7689 → 11 ∣ m →
      lychrelStep m ≠ 7689 ∧ lychrelStep m ≠ lychrelStep 7689 := by
  have check : ∀ q : Fin 698, lychrelStep (11 * (q.val+1)) ≠ 7689 ∧
      lychrelStep (11 * (q.val+1)) ≠ lychrelStep 7689 := by decide +kernel
  intro m hlo hhi hd
  let q : Fin 698 := ⟨m / 11 - 1, by omega⟩
  have eq : 11 * (q.val + 1) = m := by dsimp [q]; omega
  simpa only [eq] using check q

-- Source: https://oeis.org/A070001
theorem common_tail :
    lychrelStep (lychrelStep 7059) = 83127 ∧
    lychrelStep (lychrelStep 8778) = 83127 := by decide +kernel

private theorem step₂ : lychrelStep (lychrelStep 7689) = 83127 := by decide +kernel

theorem residual_iff :
    OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1.H1 ↔
      ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] 83127) := by
  constructor
  · intro h
    have hn : ¬ IsPalindrome10 7689 := by unfold IsPalindrome10; decide +kernel
    have hn' : ¬ IsPalindrome10 (lychrelStep 7689) := by unfold IsPalindrome10; decide +kernel
    obtain ⟨k,hk⟩ := h 7689 (by decide) (by decide) (by decide) hn
      ⟨16, by decide +kernel, by decide⟩ (by decide) (by decide) (by decide +kernel)
        (by decide +kernel) minimal
    rcases k with _|k
    · exact (hn hk).elim
    rw [iterate_succ_apply] at hk
    rcases k with _|k
    · exact (hn' hk).elim
    rw [iterate_succ_apply, step₂] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k,hk⟩ n hlo hhi hd _ _ _ _ _ _ _
    by_cases e : n = 7689
    · subst n
      exact ⟨k+2, by rw [iterate_succ_apply, iterate_succ_apply, step₂]; exact hk⟩
    obtain ⟨j, _, h⟩ := rest n (by omega) hhi hd
    exact ⟨j, h⟩

-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca212424f98dedda7f19b0b4937fa8f9a608f3ca/reductions/LychrelNumbers.no_lychrel_numbers_base10.R2.lean#L14-L50
-- Adapted from no_carry. Keep the symmetric column list for both branches.
private theorem normalize (h : H2) (n : ℕ) (hn : 0 < n)
    (hc : let l := Nat.digits 10 n
          let s := List.zipWith (· + ·) l l.reverse
          (∀ d ∈ s, d < 10) ∨ (∀ d ∈ s, d = 0 ∨ d = 11)) :
    IsPalindrome10 (lychrelStep n) := by
  let l := Nat.digits 10 n
  let s := List.zipWith (· + ·) l l.reverse
  have hnot : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlen : l.length = l.reverse.length := by simp
  have hsum : lychrelStep n = Nat.ofDigits 10 s := by
    have he := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (b := 10) hlen
    change n + Nat.ofDigits 10 l.reverse = Nat.ofDigits 10 s
    rw [show n = Nat.ofDigits 10 l from (Nat.ofDigits_digits 10 n).symm]
    exact he
  have hsymm : s.reverse = s := by
    dsimp only [s]
    rw [List.reverse_zipWith (by simp), List.reverse_reverse]
    exact List.zipWith_comm_of_comm Nat.add_comm
  obtain ⟨a, t, ha⟩ := List.exists_cons_of_ne_nil hnot
  have hnot' : l.reverse ≠ [] := by simpa
  obtain ⟨b, u, hb⟩ := List.exists_cons_of_ne_nil hnot'
  have hlast := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hbval : b = l.getLast hnot := by
    have hh : l.reverse.head? = some (l.getLast hnot) := by
      rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil hnot]
    simpa [hb] using hh
  have hbpos : 0 < b := Nat.pos_of_ne_zero (hbval ▸ hlast)
  have hFirst : s.head? = some (a + b) := by
    dsimp only [s]
    rw [hb, ha]
    rfl
  have hLast (hs : s ≠ []) : s.getLast hs ≠ 0 := by
    have he : s.getLast? = some (a + b) := by
      rw [← List.head?_reverse, hsymm, hFirst]
    rw [List.getLast?_eq_getLast_of_ne_nil hs, Option.some.injEq] at he
    omega
  change Nat.ofDigits 10 (Nat.digits 10 (lychrelStep n)).reverse = lychrelStep n
  rw [hsum]
  rcases hc with low | high
  · rw [Nat.digits_ofDigits 10 (by decide) s low hLast, hsymm]
  · have hmem : a + b ∈ s := by
      dsimp only [s]
      rw [hb, ha]
      exact List.mem_cons_self
    have he : a + b = 11 := by rcases high (a + b) hmem with z | e <;> omega
    rw [he] at hFirst
    rw [h s hsymm hFirst high, Nat.ofDigits_digits]

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1.H1 := by
  rintro ⟨k, hk⟩ h
  apply residual_iff.mpr
  refine ⟨k+1, ?_⟩
  rw [iterate_succ_apply']
  have pos (j : ℕ) : 0 < lychrelStep^[j] 83127 := by
    induction j with
    | zero => exact Nat.succ_pos _
    | succ j ih =>
      rw [iterate_succ_apply']
      exact Nat.add_pos_left ih _
  exact normalize h _ (pos k) hk

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1_H1_R1
