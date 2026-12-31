import OMAReductions.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/408094 (second-column shift argument for the preceding interval)

private def col : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let (a,b) := col n; (a+(n+1)*b, a+(n+2)*b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem cells : ∀ i : Fin 599, ¬ (2*i.val+3) ∣ (col (3*i.val+4)).1 := by
  decide +kernel

private def blk (p n : ℕ) :=
  ((List.range' 1 n).reverse.map fun k : ℕ =>
    (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p))).prod

-- Continue a second column from any index divisible by p.
private theorem shiftCol (p r n : ℕ) (hr : p ∣ r)
    (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : A 0 1 = (col r).1 ∧ A 1 1 = (col r).2) :
    (blk p n * A) 0 1 = (col (r+n)).1 ∧ (blk p n * A) 1 1 = (col (r+n)).2 := by
  induction n with
  | zero => simpa [blk] using h
  | succ n ih =>
    unfold blk at *
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons, mul_assoc, Nat.add_succ, col]
    constructor <;> rw [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2] <;>
      simp [(ZMod.natCast_eq_zero_iff r p).mpr hr] <;> ring

theorem OMA.solution : OMA.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ hm
  have first := shiftCol p 0 p (dvd_zero _) 1 (by simp [col])
  rw [mul_one, zero_add] at first
  have e := (shiftCol p p ((p-1)/2) (dvd_refl _) _ first).1
  let i : Fin 599 := ⟨(p-3)/2, by omega⟩
  have h := cells i
  have hp : 2*i.val+3 = p := by dsimp [i]; omega
  have hn : 3*i.val+4 = p+(p-1)/2 := by omega
  rw [hp, hn, ← ZMod.natCast_eq_zero_iff, ← e] at h
  exact h
