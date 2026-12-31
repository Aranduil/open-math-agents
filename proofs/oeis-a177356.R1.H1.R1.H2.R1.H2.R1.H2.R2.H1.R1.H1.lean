import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Step oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1
-- Credit: @cubeysoft
-- H1 := ∀ n x : ℕ, 2047 < n → n ≤ 4094 → 1 ≤ x → x ≤ n →     ∃ i k r : ℕ, n ≤ i ∧       let d := 2^k       let B := n + i + k + r       let q := fun t : ℕ => 2 * rumorSeq 2 n x t / (t+1+n)       (B+2) * (B+d+2) < 2 * d * 2^r ∧         ∃ flip : Bool, ∀ j < k+r,           q (i+j+d) = if flip then 1 - q (i+j) else q (i+j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbb85e0d22564c3312b84b9f9a0b687a2ced9b82/proofs/oeis-a177356.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Adapted from @KoaOkano's even-row proof, based on @StarrySky123123's
-- checkpoint sweep in proofs/oeis-a177356.R1.H2.R2.H1.R4.H1.lean.
-- Row 5278 covers every smaller offset. The sweep ends at row 155942.
open OMA.S_oeis_a177356

namespace RumorEven

private def step (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, n, x => step b d (n+1) (b*x%(n+1))

private def jump (b n d : ℕ) (l : List ℕ) :=
  ((l.map (step b d n)).filter (· != 0)).eraseDups

private def sweep (b : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], _, l => l.isEmpty
  | d::ds, n, l => if l.isEmpty then true else sweep b ds (n+d) (jump b n d l)

private theorem shift (b n x d k : ℕ) :
    rumorSeq b n x (d+k) = rumorSeq b (n+d) (rumorSeq b n x d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,rumorSeq,ih,rumorSeq]
    rw [show d+k+1+n = k+1+(n+d) by omega]

private theorem step_eq (b d n x : ℕ) : step b d n x = rumorSeq b n x d := by
  induction d generalizing n x with
  | zero => rfl
  | succ d ih =>
    rw [step,ih,show d+1=1+d by omega,shift]
    simp only [rumorSeq,Nat.add_comm 1 n]

private theorem zero (b k n : ℕ) : rumorSeq b n 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rumorSeq,ih,Nat.mul_zero,Nat.zero_mod]

private theorem follow {b n x : ℕ} {l ds : List ℕ}
    (hc : sweep b ds n l=true) (hx : x ∈ l) : rumorSeq b n x ds.sum=0 := by
  induction ds generalizing n x l with
  | nil =>
    simp [sweep] at hc
    simp [hc] at hx
  | cons d ds ih =>
    rw [sweep,if_neg (by simp;intro e;rw [e] at hx;contradiction)] at hc
    rw [List.sum_cons,shift]
    by_cases gone : rumorSeq b n x d=0
    · rw [gone,zero]
    apply ih hc
    rw [jump,List.mem_eraseDups,List.mem_filter,List.mem_map]
    exact ⟨⟨x,hx,step_eq _ _ _ _⟩,by simpa using gone⟩

private def blocks : List ℕ :=
  [32, 32] ++ List.replicate 64 64 ++ List.replicate 572 256 ++ [72]

set_option maxRecDepth 65000 in
private theorem total : blocks.sum = 150664 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 80000000 in
private theorem checked :
    sweep 2 blocks 5278 ((List.range 2639).map (2 * ·)) = true := by
  decide +kernel

theorem extinction (n s : ℕ) (hn : n < 5278) :
    rumorSeq 2 n s (155942 - n) = 0 := by
  have mem : rumorSeq 2 n s (5278 - n) ∈ (List.range 2639).map (2 * ·) := by
    obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero (show 5278 - n ≠ 0 by omega)
    rw [e, rumorSeq, show i + 1 + n = 2 * 2639 by omega, Nat.mul_mod_mul_left]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2639)), rfl⟩
  rw [show 155942 - n = 5278 - n + blocks.sum by rw [total]; omega]
  rw [shift, show n + (5278 - n) = 5278 by omega]
  exact follow checked mem

end RumorEven

/-- The long aligned block can always be taken after extinction.
The seed may be arbitrary, and all offsets below row 5278 work. -/
private theorem quiet_block (n x : ℕ) (hn : n < 5278)
    (h : rumorSeq 2 n x (155942-n) = 0) :
    ∃ i k r : ℕ, n ≤ i ∧
      let d := 2^k
      let B := n + i + k + r
      let q := fun t : ℕ => 2 * rumorSeq 2 n x t / (t+1+n)
      (B+2) * (B+d+2) < 2 * d * 2^r ∧
        ∃ flip : Bool, ∀ j < k+r,
          q (i+j+d) = if flip then 1 - q (i+j) else q (i+j) := by
  have tail (u : ℕ) : rumorSeq 2 n x (155942-n+u) = 0 := by
    induction u with
    | zero => exact h
    | succ u ih => rw [← Nat.add_assoc, rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]
  refine ⟨155942-n,0,40,by omega,?_⟩
  dsimp only
  constructor
  · rw [show n + (155942-n) = 155942 by omega]
    decide
  · refine ⟨false,fun j _ => ?_⟩
    rw [Nat.add_assoc (155942-n) j, tail, tail]
    simp

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n x _ hn _ _
  exact quiet_block n x (by omega) (RumorEven.extinction n x (by omega))
