import OMAStatements.S_oeis_a266285

open OMA.S_oeis_a266285

namespace OMA.P_oeis_a266285

/-- `w` repeated `k` times in front of `t`. -/
def blocks (w : List Bool) : ℕ → List Bool → List Bool
  | 0, t => t
  | k + 1, t => w ++ blocks w k t

theorem blocks_end (w : List Bool) (k : ℕ) (t : List Bool) :
    blocks w (k + 1) t = blocks w k (w ++ t) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (w ++ ·) ih

theorem blocks_append (w : List Bool) (k : ℕ) (u v : List Bool) :
    blocks w k u ++ v = blocks w k (u ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks, ih]

theorem scan_blocks {l c : Bool} {w w' : List Bool}
    (h : ∀ t, scan l c (w ++ t) = w' ++ scan l c t) (k : ℕ) (t : List Bool) :
    scan l c (blocks w k t) = blocks w' k (scan l c t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks, h, ih]; rfl

theorem count_blocks (w : List Bool) (k : ℕ) (t : List Bool) :
    (blocks w k t).count true = k * w.count true + t.count true := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => rw [blocks, List.count_append, ih]; ring

/-- Row `2k + 2` is `(00)^k 00101 (01)^k` and row `2k + 3` is `(11)^k 1101010 (10)^k`. -/
def word0 (k : ℕ) : List Bool :=
  blocks [false, false] k ([false, false, true, false, true] ++ blocks [false, true] k [])

def word1 (k : ℕ) : List Bool :=
  blocks [true, true] k ([true, true, false, true, false, true, false] ++ blocks [true, false] k [])

theorem phase0 (k : ℕ) : scan false false (word0 k ++ [false, false]) = word1 k := by
  rw [word0, blocks_append, List.append_assoc, blocks_append,
    scan_blocks (w' := [true, true]) (fun _ => rfl)]
  show blocks [true, true] k ([true, true, false, true, false] ++
    scan false true (blocks [false, true] k [false, false])) = _
  rw [scan_blocks (w' := [true, false]) (fun _ => rfl)]
  show blocks [true, true] k ([true, true, false, true, false] ++
    blocks [true, false] k ([true, false] ++ [])) = _
  rw [← blocks_end]
  rfl

theorem phase1 (k : ℕ) : scan true true (word1 k ++ [true, true]) = word0 (k + 1) := by
  rw [word1, blocks_append, List.append_assoc, blocks_append,
    scan_blocks (w' := [false, false]) (fun _ => rfl)]
  show blocks [false, false] k ([false, false, false, false, true, false, true] ++
    scan true false (blocks [true, false] k [true, true])) = _
  rw [scan_blocks (w' := [false, true]) (fun _ => rfl), word0, blocks_end, blocks_end]
  rfl

theorem cycle (k : ℕ) :
    (row (2 * k + 2) = word0 k ∧ background (2 * k + 2) = false) ∧
      row (2 * k + 3) = word1 k ∧ background (2 * k + 3) = true := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (2 * k + 3 + 1) = word0 (k + 1) ∧ background (2 * k + 3 + 1) = false :=
      ⟨by rw [row, ih.2.1, ih.2.2]; exact phase1 k, by rw [background, ih.2.2]; rfl⟩
    change row (2 * (k+1) + 2) = _ ∧ background (2 * (k+1) + 2) = false at h0
    exact ⟨h0,by rw [row, h0.1, h0.2]; exact phase0 _,
      by rw [background, h0.2]; rfl⟩

theorem c4 : ∀ n : ℕ, a (2 * n) = n + 1
  | 0 => rfl
  | k + 1 => by
    show (row (2 * k + 2)).count true = _
    rw [(cycle k).1.1]; simp [word0, count_blocks] <;> ring

theorem c5 : ∀ n : ℕ, a (2 * n + 1) = 3 * n + 1
  | 0 => rfl
  | k + 1 => by
    show (row (2 * k + 3)).count true = _
    rw [(cycle k).2.1]; simp [word1, count_blocks] <;> ring

theorem c1 (n : ℕ) : (a n : ℚ) = ((-1) ^ n * (3 - 2 * (n : ℚ)) + 4 * (n : ℚ) + 1) / 4 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  · rw [c4]; simp [pow_mul]; ring
  · rw [c5]; simp [pow_succ, pow_mul]; ring

theorem recQ (n : ℕ) : (a (n+4) : ℚ) = 2*a (n+2) - a n := by
  simp only [c1,pow_add]
  push_cast; ring

theorem c2 (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 2 * (a (n - 2) : ℤ) - (a (n - 4) : ℤ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact_mod_cast recQ k

open PowerSeries in
theorem c3 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) = 1 + X + 2 * X ^ 3 := by
  ring_nf
  ext (_|_|_|_|n) <;>
    simp only [← map_ofNat C,map_add,map_sub,coeff_mul_C,coeff_C_mul,coeff_X,coeff_X_pow,coeff_mul_X_pow',coeff_mk] <;> simp [
      show a 0 = 1 from rfl,show a 1 = 1 from rfl,show a 2 = 2 from rfl,show a 3 = 4 from rfl] <;> norm_num
  linarith only [recQ n]

end OMA.P_oeis_a266285

open OMA.P_oeis_a266285 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266285.main :=
  ⟨c1, c2, c3, fun n => by rw [c4]; push_cast; ring, fun n => by rw [c5]; push_cast; ring⟩
