import OMAReductions.R_oeis_a364958_R2_H1_R1_H2_R1

/-!
A backward obstruction for the greedy ternary sequence. A nonzero term
inherits its predecessor as a divisor, while it cannot repeat a value
from the prefix. Strip one leading ternary unit at a time. A prefix of
82 entries suffices for the window (391,782], in place of computing 782
greedy minima. For example, 406 descends through 163 to 82, whose value
13 does not divide 406. The index 500 is ruled out by a(52) = 500.

The short prefix checker below adapts @kumagi's version of the certificate
from @jh005479-sudo's reduction R2. Both are in the repository.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a364958.R2.H1.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a364958.R2.lean
-/

namespace TernaryDescent

open OMA.S_oeis_a364958

private def verified_step (L : List ℕ) (z : ℕ) : Bool :=
  let n:=L.length+1
  let r:=n-3^Nat.log 3 n
  let y:=L.getD (r-1) 0
  let p:=z/y
  if r=0 then decide (z=n) else
    decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ L.contains z = false) &&
      (List.range p).all (fun q => decide (q.Prime → q≠3 → L.contains (q*y) = true))

private theorem verified_step_sound (L : List ℕ) (z : ℕ) (h : verified_step L z=true) : step L=z := by
  let n:=L.length+1
  let r:=n-3^Nat.log 3 n
  let y:=L.getD (r-1) 0
  let p:=z/y
  change (if r=0 then decide (z=n) else decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ L.contains z = false) && (List.range p).all (fun q => decide (q.Prime → q≠3 → L.contains (q*y) = true))) = true at h
  by_cases stop : r=0
  · have e : z=n := by simpa only [if_pos stop,decide_eq_true_eq] using h
    change (if r=0 then n else _) = z
    rw [if_pos stop,e]
  · have hh : (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) ∧ ∀ q < p,q.Prime → q≠3 → q*y∈L := by
      simpa [stop, List.all_eq_true, imp_iff_not_or] using h
    change (if r=0 then n else _) = z
    rw [if_neg stop]
    let S:= {x : ℕ | ∃ q : ℕ,q.Prime ∧ q≠3 ∧ x=q*y ∧ x∉L}
    have member : z∈S:=⟨p,hh.1⟩
    refine le_antisymm (Nat.sInf_le member) ?_
    obtain ⟨q,hq,q3,eq,un⟩:=Nat.sInf_mem (show S.Nonempty from ⟨z,member⟩)
    have le : p ≤ q := by
      by_contra! lo
      exact un (eq ▸ hh.2 q lo hq q3)
    rw [hh.1.2.2.1,eq];exact Nat.mul_le_mul_right _ le

private theorem take_next (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.take (i+1)=l.take i ++ [l.getD i 0] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change x :: xs.take (i+1) = x :: (xs.take i ++ [xs.getD i 0])
      rw [ih i (by simpa using hi)]


private def table : List ℕ := [
  1, 2, 3, 5, 4, 6, 10, 8, 9, 7, 14, 15, 25, 20, 12,
  50, 16, 18, 35, 28, 30, 125, 40, 24, 100, 32, 27, 11, 22, 21,
  55, 44, 42, 70, 56, 45, 49, 98, 75, 175, 140, 60, 250, 80, 36,
  245, 196, 150, 625, 200, 48, 500, 64, 54, 77, 110, 105, 275, 88, 84,
  350, 112, 90, 343, 490, 375, 875, 280, 120, 1250, 160, 72, 1225, 392, 300,
  3125, 400, 96, 1000, 128, 81, 13]

private def predIndex (n : ℕ) := n - 3 ^ Nat.log 3 n

private lemma history (k : ℕ) :
    seqList k = (List.range k).map (fun i => step (seqList i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seqList, List.range_succ, List.map_append, ← ih]
    rfl

private lemma lookup (n r : ℕ) (hr : r < n) :
    (seqList n).getD r 0 = step (seqList r) := by
  rw [history, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp

private lemma entry (n : ℕ) : a (n+1) = step (seqList n) := by
  unfold a
  simpa using lookup (n+1) n (by omega)

set_option maxRecDepth 4096 in
private lemma correct : seqList 82 = table := by
  have checked : (List.range 82).all (fun i =>
      verified_step (table.take i) (table.getD i 0)) = true := by decide +kernel
  have agree (k : ℕ) (hk : k ≤ 82) : seqList k = table.take k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hi : k < 82 := by omega
      have good := List.all_eq_true.mp checked k (List.mem_range.mpr hi)
      rw [seqList, ih hi.le, verified_step_sound _ _ good, ← take_next table k hi]
  exact (agree 82 le_rfl).trans (List.take_length (l := table))

-- This implication only uses the greedy definition at a non-pivot.
private lemma predecessor (n : ℕ) (hn : 0 < n) (hr : predIndex n ≠ 0)
    (hz : a n ≠ 0) : a (predIndex n) ∣ a n ∧ a n ∉ seqList (n-1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  let r := predIndex (j+1)
  have rr : 0 < r ∧ r ≤ j := by
    have h : 0 < 3^Nat.log 3 (j+1) := by positivity
    unfold predIndex at hr
    dsimp [r, predIndex]; omega
  have len : (seqList j).length = j := by rw [history, List.length_map, List.length_range]
  have val : (seqList j).getD (r-1) 0 = a r := by
    rw [lookup j (r-1) (by omega)]
    simpa only [Nat.sub_add_cancel rr.1] using (entry (r-1)).symm
  let S := {x : ℕ | ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p * a r ∧ x ∉ seqList j}
  have form : a (j+1) = sInf S := by
    rw [entry, step, len]
    change (if predIndex (j+1) = 0 then _ else _) = _
    rw [if_neg hr]
    dsimp only [S, r, predIndex] at val ⊢
    rw [val]
  have nonempty : S.Nonempty := by
    by_contra h
    exact hz (form.trans (by rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]))
  have hit : a (j+1) ∈ S := form.symm ▸ Nat.sInf_mem nonempty
  obtain ⟨p, _, _, eq, fresh⟩ := hit
  exact ⟨⟨p, eq.trans (Nat.mul_comm _ _)⟩, fresh⟩

-- Any number of reverse steps can be used. Running out of steps
-- only weakens the divisor to 1, keeping the implication valid.
private def forced : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    if n = 0 then 1 else if n ≤ 82 then table.getD (n-1) 0
    else forced k (predIndex n)

private lemma forced_dvd (k n : ℕ) : forced k n ∣ a n := by
  induction k generalizing n with
  | zero => exact one_dvd _
  | succ k ih =>
    rw [forced]
    split
    · exact one_dvd _
    next hn =>
      split
      next h =>
        rw [← correct, lookup 82 (n-1) (by omega)]
        have e := entry (n-1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
        exact dvd_of_eq e.symm
      next =>
        by_cases h0 : predIndex n = 0
        · rw [h0]
          cases k <;> simp [forced]
        by_cases hz : a n = 0
        · rw [hz]; exact dvd_zero _
        exact (ih _).trans (predecessor n (by omega) h0 hz).1

private lemma fresh500 : a 500 ≠ 500 := by
  intro e
  have f := (predecessor 500 (by decide) (by decide +kernel) (by omega)).2
  rw [e] at f
  have h : 500 ∈ seqList 82 := by rw [correct]; decide +kernel
  rw [history] at h f
  obtain ⟨i, hi, he⟩ := List.mem_map.mp h
  exact f (List.mem_map.mpr ⟨i, List.mem_range.mpr
    (lt_trans (List.mem_range.mp hi) (by decide)), he⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma screen : ∀ i : Fin 196, let n := 392+2*i.val
    ¬3 ∣ n → forced 6 n ∣ n → n ≠ 500 →
    (Nat.digits 3 n).sum ≠ (n.primeFactorsList.filter (fun p => p ≠ 3)).length+1 := by
  decide +kernel

theorem exclude (n : ℕ) (lo : 391 < n) (hi : n ≤ 782) (core : ¬3 ∣ n)
    (even : Even n) (weight : (Nat.digits 3 n).sum =
      (n.primeFactorsList.filter (fun p => p ≠ 3)).length+1) : a n ≠ n := by
  intro e
  obtain ⟨k, hk⟩ := even
  let i : Fin 196 := ⟨k-196, by omega⟩
  have hn : 392+2*i.val = n := by dsimp [i]; omega
  have test := screen i
  dsimp only at test
  rw [hn] at test
  have d := forced_dvd 6 n
  rw [e] at d
  exact test core d (by rintro rfl; exact fresh500 e) weight

end TernaryDescent

theorem OMA.solution : OMA.R_oeis_a364958_R2_H1_R1_H2_R1.H1 := TernaryDescent.exclude
