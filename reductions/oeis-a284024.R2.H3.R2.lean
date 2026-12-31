import OMAReductions.R_oeis_a284024_R2

-- Credit: @qtyan0721. AI-assisted proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R1.lean
-- Reflection and origin arguments of R1, and checkerboard pairing from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284025.R2.lean
-- Related: the two-state test by @ipt01titus, PR 306064, for A284026.

/-!
Rule 782. A switch between two sites suffices for the inner clock.

At odd times from 27 we need just one of (4,3) and (5,2) lit.
Neither must remain lit individually. Four exterior sites at the
intervening even time decide whether this disjunction is preserved
for EVERY nonempty pair. This robust test is exact for free incoming
pairs (see switch_iff). It is only sufficient for the actual orbit.
The initial pattern is finite. The exterior restriction remains open.
-/

namespace OMA.R_oeis_a284024_R2_H3_R2
open OMA.S_oeis_a284024 (cell)

def H1 : Prop :=
  cell 782 27 3 0 = false ∧ cell 782 27 2 1 = true ∧
  cell 782 27 3 2 = false ∧ cell 782 27 4 1 = true ∧
  cell 782 27 3 3 = false ∧ cell 782 27 1 0 = false ∧
  (cell 782 27 4 3 = true ∨ cell 782 27 5 2 = true)

def H2 : Prop :=
  ∀ t : ℕ, 28 ≤ t → t % 2 = 0 →
    cell 782 t 4 4 = cell 782 t 5 3 →
    (cell 782 t 4 4).toNat + (cell 782 t 6 2).toNat + (cell 782 t 5 1).toNat ≤ 1

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl
  have idempotent (c e w n s : Bool) : update (update c e w n s) e w n s = update c e w n s := by
    unfold update
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have isolated (c : Bool) : update c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

lemma step (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 *
      ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
       (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := rfl

theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [step]
    norm_num only
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

theorem switch_iff (a b c l : Bool) :
    let F := fun s e w u d : Bool =>
      (782 : ℕ).testBit (s.toNat + 2 * (e.toNat + w.toNat + u.toNat + d.toNat))
    (a = b → a.toNat + c.toNat + l.toNat ≤ 1) ↔
    ∀ x y : Bool, (x = true ∨ y = true) →
      F x b false a false = true ∨ F y c false b l = true := by
  cases a <;> cases b <;> cases c <;> cases l <;> decide

lemma interior (t : ℕ) (z : cell 782 t 3 0 = false)
    (s : cell 782 t 2 1 = true) (p : cell 782 t 3 2 = false)
    (q : cell 782 t 4 1 = true) (m : cell 782 t 3 3 = false)
    (w : cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) :
    cell 782 (t+1) 2 0 = false ∧ cell 782 (t+1) 4 0 = false ∧
    cell 782 (t+1) 2 2 = false ∧ cell 782 (t+1) 3 1 = false ∧
    cell 782 (t+1) 3 3 = false ∧ cell 782 (t+1) 4 2 = false ∧
    cell 782 (t+1) 1 1 = cell 782 t 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step]
    norm_num only
    rw [cell_neg_j t 2 1, z, s]
    cases cell 782 t 2 0 <;> cases cell 782 t 1 0 <;> rfl
  · rw [step]
    norm_num only
    rw [cell_neg_j t 4 1, z, q]
    cases cell 782 t 4 0 <;> cases cell 782 t 5 0 <;> rfl
  · rw [step]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 2 1, p, s]
    cases cell 782 t 2 2 <;> rfl
  · rw [step]
    norm_num only
    rw [q, s, p, z]
    cases cell 782 t 3 1 <;> rfl
  · rw [step]
    norm_num only
    rw [cell_swap t 4 3, cell_swap t 3 2, p, m]
    cases cell 782 t 4 3 <;> rfl
  · rw [step]
    norm_num only
    rw [p, q]
    rcases w with h | h
    · rw [h]
      cases cell 782 t 4 2 <;> cases cell 782 t 5 2 <;> rfl
    · rw [h]
      cases cell 782 t 4 2 <;> cases cell 782 t 4 3 <;> rfl
  · rw [step]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 1 0, s]
    cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl

lemma clockStep (t : ℕ) (odd : t % 2 = 1)
    (z : cell 782 t 3 0 = false) (s : cell 782 t 2 1 = true)
    (p : cell 782 t 3 2 = false) (q : cell 782 t 4 1 = true)
    (i : cell 782 (t+1) 2 0 = false) (j : cell 782 (t+1) 4 0 = false)
    (u : cell 782 (t+1) 2 2 = false) (v : cell 782 (t+1) 3 1 = false)
    (a : cell 782 (t+1) 3 3 = false) (b : cell 782 (t+1) 4 2 = false)
    (d : cell 782 (t+1) 1 1 = cell 782 t 1 0) :
    cell 782 (t+2) 3 0 = false ∧ cell 782 (t+2) 2 1 = true ∧
    cell 782 (t+2) 3 2 = false ∧ cell 782 (t+2) 4 1 = true ∧
    cell 782 (t+2) 3 3 = false ∧ cell 782 (t+2) 1 0 = !cell 782 t 1 0 := by
  rw [show t+2 = t+1+1 by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step]
    norm_num only
    rw [cell_neg_j (t+1) 3 1, v, i, j, paired t 3 0 (by omega), z]
    rfl
  · rw [step]
    norm_num only
    rw [v, u, i, paired t 2 1 (by omega), s]
    cases cell 782 (t+1) 1 1 <;> rfl
  · rw [step]
    norm_num only
    rw [b, u, a, v, paired t 3 2 (by omega), p]
    rfl
  · rw [step]
    norm_num only
    rw [v, b, j, paired t 4 1 (by omega), q]
    cases cell 782 (t+1) 5 1 <;> rfl
  · exact (paired (t+1) 3 3 (by omega)).trans a
  · rw [step]
    norm_num only
    rw [cell_neg_j (t+1) 1 1, d, i, origin, paired t 1 0 (by omega)]
    cases cell 782 t 1 0 <;> rfl

theorem orbit (h : H1) (g : H2) (n : ℕ) :
    let t := 27+2*n
    cell 782 t 3 0 = false ∧ cell 782 t 2 1 = true ∧
    cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
    cell 782 t 3 3 = false ∧ cell 782 t 1 0 = decide (n%2=1) ∧
    (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let t := 27+2*n
    have odd : t % 2 = 1 := by unfold t; omega
    obtain ⟨z,s,p,q,m,r,w⟩ := ih
    obtain ⟨i,j,u,v,a,b,d⟩ := interior t z s p q m w
    obtain ⟨Z,S,P,Q,M,R⟩ := clockStep t odd z s p q i j u v a b d
    dsimp only
    rw [show 27+2*(n+1) = t+2 by unfold t; omega]
    refine ⟨Z,S,P,Q,M,?_,?_⟩
    · rw [R, show cell 782 t 1 0 = decide (n%2=1) from r]
      by_cases hn : n%2 = 1
      · simp [hn, show (n+1)%2 ≠ 1 by omega]
      · simp [hn, show (n+1)%2 = 1 by omega]
    · have guard := g (t+1) (by unfold t; omega) (by omega)
      have keep := (switch_iff (cell 782 (t+1) 4 4) (cell 782 (t+1) 5 3)
        (cell 782 (t+1) 6 2) (cell 782 (t+1) 5 1)).mp guard
      rw [show t+2 = t+1+1 by omega, step (t+1) 4 3, step (t+1) 5 2]
      norm_num only
      rw [a, b, paired t 4 3 (by omega), paired t 5 2 (by omega)]
      exact keep _ _ w

theorem main : H1 → H2 → OMA.R_oeis_a284024_R2.H3 := by
  intro h g k
  have e := (orbit h g (1009+4*k)).2.2.2.2.2.1
  rw [show 27+2*(1009+4*k) = 2045+8*k by omega,
    show (1009+4*k)%2 = 1 by omega] at e
  exact e

end OMA.R_oeis_a284024_R2_H3_R2
