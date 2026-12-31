import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A336344
-- Companion proofs for three A336344 branches share the step-count test.

open OMA.S_oeis_a336344

-- Check a proposed number of Euclidean divisions by recursion on the
-- length. A zero denominator must occur exactly at the proposed last step.
private def exactSteps : ℕ → ℕ → ℕ → Bool
  | 0, _, b => decide (b = 0)
  | j+1, a, b => decide (b ≠ 0) && exactSteps j b (a % b)

private lemma steps_sound (j a b : ℕ) (h : exactSteps j a b = true) :
    cfLen a b = j := by
  induction j generalizing a b with
  | zero =>
    rw [exactSteps, decide_eq_true_eq] at h
    have hb : b = 0 := h
    rw [hb, cfLen]
  | succ j ih =>
    cases b with
    | zero => simp [exactSteps] at h
    | succ b =>
      rw [exactSteps, Bool.and_eq_true] at h
      rw [cfLen, ih (b+1) (a % (b+1)) h.2]

-- Entries are pairs (denominator, unsquared length), shared by many inputs.
private def candidates : List (ℕ × ℕ) :=
  [(31,4),(65,4),(17,4),(59,4),(25,4),(83,5),(5,2),(5,3),(19,3),
   (89,6),(13,3),(31,3),(35,4),(23,5),(91,3),(7,3),(67,5),(43,4)]

private def hit (n : ℕ) : Bool :=
  candidates.any fun x =>
    decide (1 ≤ x.1 ∧ x.1 ≤ 91 ∧ x.1 ≤ n ∧ Nat.gcd n x.1 = 1) &&
      (exactSteps x.2 n x.1 && exactSteps (2*x.2) (n^2) (x.1^2))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
private lemma checked :
    (List.range 91).all (fun i =>
      let n := 32 * (i + 3) + 6
      if n % 3 = 0 then hit n else true) = true := by
  decide +kernel

-- The bound on k and the interval here are stronger than the target.
private lemma covered (n : ℕ) (lo : 71 ≤ n) (hi : n ≤ 3000)
    (mod32 : n % 32 = 6) (hmod : n % 3 = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 91 ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
      cfLen (n^2) (k^2) = 2 * cfLen n k := by
  have h := List.all_eq_true.mp checked (n / 32 - 3) (List.mem_range.mpr (by omega))
  change (let n := 32 * (n / 32 - 3 + 3) + 6; if n % 3 = 0 then hit n else true) = true at h
  rw [show 32 * (n / 32 - 3 + 3) + 6 = n by omega] at h
  have found : hit n = true := by simpa only [if_pos hmod] using h
  unfold hit at found
  obtain ⟨⟨k,j⟩,_,ok⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨lk,uk,kn,hg⟩,e,f⟩ := ok
  exact ⟨k,lk,uk,kn,hg,by rw [steps_sound j n k e, steps_sound (2*j) (n^2) (k^2) f]⟩

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi mod32 h27
  have hmod : n % 3 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h27
    omega
  obtain ⟨k,lk,_,kn,hg,eq⟩ := covered n (by omega) (by omega) mod32 hmod
  intros
  exact ⟨k,lk,kn,hg,eq⟩
