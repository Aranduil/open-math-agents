import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://lefttosolve.com/r/193329#proofs/Erdos677.erdos_677.R2.H2.R1.H2.R3.H1.R1.H2.R1.H2.R1.H1.lean
-- H1 := ∀ m n : ℕ, 600 < m → m ≤ 1200 → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

/-! 長さ8の最小公倍数を並べ、601以上の始点に対応する値が他の始点と異なることを確かめる。 -/

private def row (i : ℕ) : ℕ × ℕ := (Finset.lcmInterval i 8, i)

-- 残りの比較回数で再帰し、両方のリストの要素をすべて残す。
private def combine : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
      if x.1 ≤ y.1 then x :: combine k xs (y :: ys)
      else y :: combine k (x :: xs) ys

private theorem mem_combine (k : ℕ) (p : ℕ × ℕ) (xs ys : List (ℕ × ℕ)) :
    p ∈ combine k xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction k generalizing xs ys with
  | zero => simp [combine]
  | succ k ih =>
    cases xs <;> cases ys <;> simp [combine]
    split <;> simp only [List.mem_cons, ih] <;> tauto

-- 区間[lo, lo + count)を二分して併合する。11回の二分で各区間は高々1点になる。
private def block : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, lo, count => (List.range count).map fun i => row (lo + i)
  | d + 1, lo, count =>
      combine count (block d lo (count / 2)) (block d (lo + count / 2) (count - count / 2))

private theorem mem_block (d lo count i : ℕ) (h : lo ≤ i) (hi : i < lo + count) :
    row i ∈ block d lo count := by
  induction d generalizing lo count with
  | zero =>
    rw [block, List.mem_map]
    exact ⟨i - lo, List.mem_range.mpr (by omega), by rw [Nat.add_sub_of_le h]⟩
  | succ d ih =>
    rw [block, mem_combine]
    by_cases hmid : i < lo + count / 2
    · exact Or.inl (ih _ _ h hmid)
    · exact Or.inr (ih _ _ (by omega) (by omega))

private def entries := block 11 0 1201

private def separated (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ 600 ∧ b.2 ≤ 600)

private instance : DecidableRel separated :=
  fun a b => by unfold separated; infer_instance

private instance : Trans separated separated separated where
  trans := by
    intro a b c hab hbc
    unfold separated at *
    omega

private theorem row_mem (i : ℕ) (hi : i ≤ 1200) : row i ∈ entries := by
  exact mem_block 11 0 1201 i (by omega) (by omega)

private theorem conclude (h : entries.IsChain separated) :
    ∀ m n : ℕ, 600 < m → m ≤ 1200 → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8 := by
  intro m n hlo hhi hgap
  have hp := List.isChain_iff_pairwise.mp h
  let r := fun a b : ℕ × ℕ => a.1 = b.1 → 600 < a.2 → a.2 = b.2
  have hf : entries.Pairwise r := hp.imp (by
    intro a b hab
    unfold separated at hab
    dsimp [r]
    omega)
  have hr : entries.Pairwise (flip r) := hp.imp (by
    intro a b hab
    unfold separated at hab
    dsimp [flip, r]
    omega)
  intro heq
  have hh : m = n := List.Pairwise.forall_of_forall_of_flip
    (fun x _ _ _ => rfl) hf hr (row_mem m hhi) (row_mem n (by omega)) heq hlo
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chain : entries.IsChain separated := by decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact conclude chain
