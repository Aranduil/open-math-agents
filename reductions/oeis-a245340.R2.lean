import OMAStatements.S_oeis_a245340

-- Reduction oeis-a245340.R2 of A245340 (inverse of Quet's sequence)
-- Credit: @thatoneguy006
-- Sources: https://oeis.org/A245340 and https://oeis.org/A125717
-- Statement by @PieLord757. See also @HoganV, PR 301370, for a
-- different criterion involving vacancies at slope-three returns.

namespace OMA.R_oeis_a245340_R2
open OMA.S_oeis_a245340

-- Read quotients backwards from a terminal step with quotient 3.
-- First ask for arbitrarily long runs of positive quotients with
-- adjacent sum at most four and terminal remainder zero.
def H1 : Prop :=
  ∀ J : ℕ, ∃ W : ℕ, 4 * J + 4 < W ∧
    A125717 W % W = 0 ∧ A125717 W / W = 3 ∧
    ∀ i < J, 0 < A125717 (W - (i + 1)) / (W - (i + 1)) ∧
      A125717 (W - (i + 1)) / (W - (i + 1)) + A125717 (W - i) / (W - i) ≤ 4

-- Any fixed initial segment of a sufficiently long such run is
-- seen again with terminal remainder two. Short exceptional words
-- which do not extend to long runs need not be seen again.
def H2 : Prop :=
  ∀ L : ℕ, ∃ J ≥ L, ∀ W : ℕ, 4 * J + 4 < W →
    A125717 W % W = 0 → A125717 W / W = 3 →
    (∀ i < J, 0 < A125717 (W - (i + 1)) / (W - (i + 1)) ∧
      A125717 (W - (i + 1)) / (W - (i + 1)) + A125717 (W - i) / (W - i) ≤ 4) →
    ∃ V : ℕ, 4 * L + 4 < V ∧ A125717 V % V = 2 ∧
      ∀ i ≤ L, A125717 (W - i) / (W - i) = A125717 (V - i) / (V - i)

-- Prefix and minimum arguments adapted from @HoganV's A245340 R1,
-- https://github.com/lefttosolve2/open-math-agents/pull/301370
-- Its next-term identity credits the LTS Wiki source
-- https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/oeis-a365861.R1.H1.R1.lean#L29-L32
lemma pre_next (n : ℕ) : pre (n+1) = pre n ++ [A125717 (n+1)] := by
  simp [A125717, pre]

lemma appeared {v n : ℕ} (hv : v ∈ pre n) : ∃ i : ℕ, A125717 i = v := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simpa [pre, A125717, eq_comm] using hv
  | succ n ih =>
    rw [pre_next, List.mem_append, List.mem_singleton] at hv
    exact hv.elim ih (fun h => ⟨n+1, h.symm⟩)

lemma greedy_step (n : ℕ) :
    A125717 (n+1) ∉ pre n ∧ A125717 (n+1) ≡ A125717 n [MOD n+1] ∧
    ∀ v : ℕ, v ∉ pre n → v ≡ A125717 n [MOD n+1] → A125717 (n+1) ≤ v := by
  let S := {v : ℕ | v ∉ pre n ∧ v ≡ A125717 n [MOD n+1]}
  have ne : S.Nonempty := by
    refine ⟨(n+1) * ((pre n).sum+1) + A125717 n, ?_, Nat.ModEq.modulus_mul_add⟩
    intro hv
    have ht := List.le_sum_of_mem hv
    rw [Nat.succ_mul] at ht
    omega
  have hs : A125717 (n+1) = sInf S := by simp [S, A125717, pre]
  rw [hs]
  have hm : sInf S ∈ S := Nat.sInf_mem ne
  exact ⟨hm.1, hm.2, fun v hv he => Nat.sInf_le (s := S) (m := v) ⟨hv, he⟩⟩

lemma used (n : ℕ) (hn : 0 < n) : ∃ i : ℕ, A125717 i = A125717 n % n := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases h : A125717 (n+1) % (n+1) ∈ pre n
    · exact appeared h
    · refine ⟨n+1, le_antisymm ?_ (Nat.mod_le _ _)⟩
      exact (greedy_step n).2.2 _ h ((Nat.mod_modEq _ _).trans (greedy_step n).2.1)

lemma descend (n : ℕ) (hn : 0 < n)
    (small : A125717 (n+1) % (n+1) + A125717 n / n < n) :
    A125717 n % n = A125717 (n+1) % (n+1) + A125717 n / n ∧
    A125717 n / n ≠ A125717 (n+1) / (n+1) := by
  have split : A125717 n + A125717 n / n =
      (n+1) * (A125717 n / n) + A125717 n % n := by
    rw [Nat.succ_mul]
    have := Nat.div_add_mod (A125717 n) n
    omega
  have c : A125717 n + A125717 n / n ≡ A125717 n % n [MOD n+1] := by
    rw [split]
    exact Nat.ModEq.modulus_mul_add
  have d := ((Nat.mod_modEq (A125717 (n+1)) (n+1)).trans
    (greedy_step n).2.1).add_right (A125717 n / n)
  have e := c.symm.trans d.symm
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (Nat.mod_lt (A125717 n) hn)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt small)] at e
  refine ⟨e, fun hq => (greedy_step n).1 ?_⟩
  have same : A125717 n = A125717 (n+1) := by
    rw [e, hq] at split
    have := Nat.div_add_mod (A125717 (n+1)) (n+1)
    omega
  rw [← same]
  cases n with
  | zero => omega
  | succ n => simp [pre_next]

-- A matched pair of runs covers two translates of the same walk.
-- If a backwards jump is larger than one, its predecessor was one.
-- The extra covered point in the induction hypothesis bridges this jump.
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245340.main := by
  intro runs matchRun L
  obtain ⟨J, hJ, transfer⟩ := matchRun L
  obtain ⟨W, hw, rw0, qw, good⟩ := runs J
  obtain ⟨V, hv, rv0, eq⟩ := transfer W hw rw0 qw good
  let seen := fun x : ℕ => ∃ j, A125717 j = x
  have walk (i : ℕ) (hi : i ≤ L) :
      ∃ r, A125717 (W - i) % (W - i) = r ∧
        A125717 (V - i) % (V - i) = r + 2 ∧ i ≤ r ∧ r ≤ 3*i ∧
        0 < A125717 (W - i) / (W - i) ∧
        (∀ x ≤ r, seen x) ∧
        (A125717 (W - i) / (W - i) = 1 → seen (r + 1)) := by
    induction i with
    | zero =>
      simp only [Nat.sub_zero]
      refine ⟨0, rw0, rv0, le_rfl, by decide, by omega, ?_, by omega⟩
      intro x hx
      rw [show x = 0 by omega, ← rw0]
      exact used W (by omega)
    | succ i ih =>
      obtain ⟨r, wr, vr, low, high, pos, covered, extra⟩ := ih (by omega)
      obtain ⟨step, pair⟩ := good i (by omega)
      have same := eq (i + 1) hi
      have dw := descend (W - (i + 1)) (by omega)
      have dv := descend (V - (i + 1)) (by omega)
      rw [show W - (i + 1) + 1 = W - i by omega, wr] at dw
      rw [show V - (i + 1) + 1 = V - i by omega, vr] at dv
      obtain ⟨wr', diff⟩ := dw (by omega)
      obtain ⟨vr', _⟩ := dv (by omega)
      let d := A125717 (W - (i + 1)) / (W - (i + 1))
      have two : seen (r + 2) := vr ▸ used (V - i) (by omega)
      have last : seen (r + d) := wr' ▸ used (W - (i + 1)) (by omega)
      refine ⟨r + d, wr', by omega, by omega, by omega, step, ?_, ?_⟩
      · intro x hx
        by_cases h : x ≤ r
        · exact covered x h
        by_cases h' : x = r + d
        · exact h'.symm ▸ last
        by_cases h'' : x = r + 2
        · exact h''.symm ▸ two
        rw [show x = r + 1 by omega]
        exact extra (by omega)
      · intro h
        rw [show r + d + 1 = r + 2 by omega]
        exact two
  obtain ⟨r, _, _, hr, _, _, cover, _⟩ := walk L le_rfl
  have h : ∃ i, A125717 i = L := cover L hr
  unfold a
  rw [dif_pos h]
  omega

end OMA.R_oeis_a245340_R2
