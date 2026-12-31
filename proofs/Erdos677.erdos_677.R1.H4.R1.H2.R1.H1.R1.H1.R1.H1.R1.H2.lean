import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/reductions/Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean

-- Source: https://lefttosolve.com/r/167387#reductions/Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean
-- Width-five instance of the interval certificate designed with Gemini Neon.
-- The definition of Finset.lcmInterval is due to the Formal Conjectures Authors.
-- Compute each interval by adjoining one endpoint at a time.
-- The Boolean check only compares disjoint intervals with 151 ≤ m ≤ 300.
namespace Erdos677KernelProof

private def lcmFast : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, k + 1 => Nat.lcm (m + k + 1) (lcmFast m k)

private lemma lcmInterval_eq_lcmFast (m : ℕ) : ∀ k : ℕ, Finset.lcmInterval m k = lcmFast m k
  | 0 => by
    simp [Finset.lcmInterval, lcmFast]
  | k + 1 => by
    have hIoc : Finset.Ioc m (m + (k + 1)) = insert (m + (k + 1)) (Finset.Ioc m (m + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [Finset.lcmInterval, hIoc, Finset.lcm_insert]
    change Nat.lcm (m + (k + 1)) (Finset.lcmInterval m k) = Nat.lcm (m + k + 1) (lcmFast m k)
    rw [lcmInterval_eq_lcmFast m k, Nat.add_assoc]

private def lcmList (k : ℕ) : List ℕ :=
  (List.range 301).map (fun n => lcmFast n k)

private def checkValAgainstList (v : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => decide (v ≠ w) && checkValAgainstList v ws

private def checkFrom (k : ℕ) (L : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: vs =>
    checkValAgainstList v (L.drop (max 151 (n + k))) && checkFrom k L (n + 1) vs

private lemma checkValAgainstList_sound {v : ℕ} {l : List ℕ}
    (h : checkValAgainstList v l = true) : ∀ w ∈ l, v ≠ w := by
  induction l with
  | nil =>
    intro w hw
    cases hw
  | cons x xs ih =>
    simp only [checkValAgainstList, Bool.and_eq_true, decide_eq_true_eq] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact h.1
    · exact ih h.2 w hmem

private lemma checkFrom_sound (k : ℕ) (L : List ℕ) :
    ∀ (i : ℕ) (xs : List ℕ),
      checkFrom k L i xs = true →
      ∀ (j : ℕ) (v : ℕ), xs[j]? = some v →
      ∀ w ∈ L.drop (max 151 (i + j + k)), v ≠ w
  | _, [], _, _, _, h => by simp at h
  | i, x :: xs, h, 0, v, hv => by
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    simpa [Nat.add_zero] using checkValAgainstList_sound h.1
  | i, x :: xs, h, j + 1, v, hv => by
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hv
    have ih := checkFrom_sound k L (i + 1) xs h.2 j v hv
    have hidx : i + 1 + j + k = i + (j + 1) + k := by omega
    rw [hidx] at ih
    exact ih

private lemma lcmInterval_ne_of_check (k : ℕ)
    (hcheck : checkFrom k (lcmList k) 0 (lcmList k) = true) :
    ∀ m n : ℕ, 150 < m → m ≤ 300 → m ≥ n + k →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro m n hm1 hm2 hmn
  rw [lcmInterval_eq_lcmFast, lcmInterval_eq_lcmFast]
  have hn : n < 301 := by omega
  have hm : m < 301 := by omega
  have hdm : max 151 (n + k) ≤ m := by omega
  have hLn : (lcmList k)[n]? = some (lcmFast n k) := by
    simp [lcmList, List.getElem?_map, List.getElem?_range hn]
  have hLm : (lcmList k)[m]? = some (lcmFast m k) := by
    simp [lcmList, List.getElem?_map, List.getElem?_range hm]
  have hmem : lcmFast m k ∈ (lcmList k).drop (max 151 (n + k)) := by
    have hdrop :
        ((lcmList k).drop (max 151 (n + k)))[m - max 151 (n + k)]? = some (lcmFast m k) := by
      rw [List.getElem?_drop, Nat.add_sub_of_le hdm]
      exact hLm
    exact List.mem_of_getElem? hdrop
  have hne := checkFrom_sound k (lcmList k) 0 (lcmList k) hcheck n (lcmFast n k) hLn (lcmFast m k)
  rw [Nat.zero_add] at hne
  exact (hne hmem).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma check_k5 : checkFrom 5 (lcmList 5) 0 (lcmList 5) = true := by
  decide +kernel

end Erdos677KernelProof


theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m n hm hbound hgap _
  exact Erdos677KernelProof.lcmInterval_ne_of_check 5 Erdos677KernelProof.check_k5 m n hm hbound hgap
