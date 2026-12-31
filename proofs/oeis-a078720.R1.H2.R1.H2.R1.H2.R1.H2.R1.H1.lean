import OMAReductions.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A078720 (Joseph L. Pe, comment 1)
-- The map is not accelerated. We prove the optimal strict descent
-- bound on each of the two ranges below, then iterate the descents.


namespace FirstDrops
open Function OMA.S_oeis_a078720

-- Search only until the first descent. There are no stored oracles.
private def dropBelow (a : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < a)
  | k+1, x => if x < a then true else dropBelow a k (f x)

private lemma descent {a k x : ℕ} (hx : 0 < x) (h : dropBelow a k x = true) :
    ∃ j ≤ k, 0 < f^[j] x ∧ f^[j] x < a := by
  induction k generalizing x with
  | zero => exact ⟨0,le_rfl,hx,of_decide_eq_true h⟩
  | succ k ih =>
    rw [dropBelow] at h
    split at h
    · exact ⟨0, by omega, hx, by simpa⟩
    · have hp : 0 < f x := by unfold f; split <;> omega
      obtain ⟨j,hj,hs⟩ := ih hp h
      exact ⟨j+1, by omega, by rw [iterate_succ_apply]; exact hs⟩

abbrev selected (n : ℕ) :=
  ([155,159,167,191,207,223,231,239,251,255] : List ℕ).contains (n % 256)

def Drops (n k : ℕ) := ∃ j ≤ k, 0 < f^[j] n ∧ f^[j] n < n

private def cap (n : ℕ) := if 4000 < n ∧ selected n = true then 114 else 132

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ i : Fin 64, ∀ j : Fin 125,
    let n := 1+i.val*125+j.val
    1 < n → dropBelow n (cap n) n = true := by
  decide +kernel

private theorem falls (n : ℕ) (lo : 1 < n) (hi : n ≤ 8000) : Drops n (cap n) := by
  let i : Fin 64 := ⟨(n-1)/125, by omega⟩
  let j : Fin 125 := ⟨(n-1)%125, by omega⟩
  have e : 1+i.val*125+j.val = n := by dsimp [i,j]; omega
  have H := table i j
  simp only [e] at H
  exact descent (by omega) (H lo)

private lemma lower {n k t : ℕ} (h : ∀ j : Fin t, n ≤ f^[j.val] n)
    (d : Drops n k) : t ≤ k := by
  obtain ⟨j,hj,_,lt⟩ := d
  by_contra! hk
  exact lt.not_ge (h ⟨j, by omega⟩)

-- A single obstruction suffices for the reverse implication in each case.
set_option maxRecDepth 4096 in
private theorem slow :
    (∀ j : Fin 132, 703 ≤ f^[j.val] 703) ∧ (∀ j : Fin 114, 4255 ≤ f^[j.val] 4255) := by
  decide +kernel

theorem sharp_all (k : ℕ) :
    (∀ n, 1 < n → n ≤ 8000 → Drops n k) ↔ 132 ≤ k := by
  constructor
  · intro h
    exact lower slow.1 (h 703 (by decide) (by decide))
  · intro hk n lo hi
    obtain ⟨j,hj,hd⟩ := falls n lo hi
    unfold cap at hj
    exact ⟨j,by split at hj <;> omega,hd⟩

theorem sharp_requested (k : ℕ) :
    (∀ n, 4000 < n → n ≤ 8000 → selected n = true → Drops n k) ↔ 114 ≤ k := by
  constructor
  · intro h
    exact lower slow.2 (h 4255 (by decide) (by decide) (by decide))
  · intro hk n lo hi hs
    obtain ⟨j,hj,hd⟩ := falls n (by omega) hi
    rw [cap,if_pos ⟨lo,hs⟩] at hj
    exact ⟨j,hj.trans hk,hd⟩

theorem reaches (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 8000) : ∃ j, f^[j] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact ⟨0,h⟩
    obtain ⟨j,_,ha,hb⟩ := (sharp_all 132).mpr le_rfl n (by omega) hi
    obtain ⟨s,hs⟩ := ih _ hb ha (hb.le.trans hi)
    exact ⟨s+j, by rw [iterate_add_apply]; exact hs⟩

end FirstDrops

theorem OMA.solution : OMA.R_oeis_a078720_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hs
  obtain ⟨j,_,ha,hb⟩ := (FirstDrops.sharp_requested 114).mpr le_rfl n lo hi hs
  obtain ⟨s,e⟩ := FirstDrops.reaches _ ha (hb.le.trans hi)
  exact ⟨s+j, by rw [Function.iterate_add_apply]; exact e⟩
