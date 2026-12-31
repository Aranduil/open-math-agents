import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: Williamson four-circulant construction. Seeds found by an independent search.

/-
Binary codes obtained by puncturing normalized Williamson arrays.
Each bit occupies the low place of one byte. Reducing a masked XOR
modulo 255 counts different positions when the length is below 255.
Only the final distances need verification, not the construction.
-/

open Finset

namespace PuncturedCodes

private def mask : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 256 * mask n

private theorem count (n z : ℕ) (hn : n < 255) :
    #{i : Fin n | z.testBit (8 * i.val)} = (z &&& mask n) % 255 := by
  induction n generalizing z with
  | zero => simp [mask]
  | succ n ih =>
    have low : (z &&& mask (n+1)) % 256 = z % 2 := by
      rw [show 256 = 2^8 by rfl, Nat.and_mod_two_pow, mask,
        show (1 + 256 * mask n) % 2^8 = 1 by omega, Nat.and_one_is_mod]
      omega
    have high : (z &&& mask (n+1)) / 256 = z / 2^8 &&& mask n := by
      rw [show 256 = 2^8 by rfl, Nat.and_div_two_pow, mask,
        show (1 + 256 * mask n) / 2^8 = mask n by omega]
    have small := card_filter_le univ (fun i : Fin n =>
      (z / 2^8).testBit (8 * i.val) = true)
    rw [card_univ, Fintype.card_fin] at small
    have step := ih (z / 2^8) (by omega)
    rw [card_filter] at step small
    rw [card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, mul_zero, Nat.testBit_zero, decide_eq_true_eq,
      Fin.val_succ, Nat.mul_succ, ← Nat.testBit_div_two_pow]
    have hh := Nat.mod_add_div (z &&& mask (n+1)) 256
    split <;> omega

private def good (m x y : ℕ) : Bool :=
  let d := ((x ^^^ y) &&& mask (4*m-2)) % 255
  d == 2*m-1 || d == 2*m

private def pairs (m : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => l.all (good m a) && pairs m l

private theorem sound (m : ℕ) (l : List ℕ) (h : pairs m l = true) :
    l.Pairwise (fun x y => good m x y = true) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [pairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

private def Codes (m : ℕ) : Prop :=
  ∃ c : Fin (4 * m - 3) → Fin (4 * m - 2) → Bool,
    ∀ i j, i ≠ j →
      #{x | c i x ≠ c j x} = 2 * m - 1 ∨ #{x | c i x ≠ c j x} = 2 * m

private theorem certify (m : ℕ) (l : List ℕ) (hm : m ≤ 34)
    (hl : l.length = 4*m-3) (hp : pairs m l = true) : Codes m := by
  let row (i : Fin (4*m-3)) := l[i.val]'(by omega)
  refine ⟨fun i x => (row i).testBit (8 * x.val), ?_⟩
  intro i j hij
  have h := List.pairwise_iff_getElem.mp (sound m l hp)
  have g : good m (row i) (row j) = true := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i.val j.val (by omega) (by omega) hlt
    · have q : good m (row j) (row i) = true :=
        h j.val i.val (by omega) (by omega) hgt
      unfold good at q ⊢
      rwa [Nat.xor_comm]
  have eq : ∀ x : Fin (4*m-2), (row i).testBit (8*x.val) ≠ (row j).testBit (8*x.val) ↔
      (row i ^^^ row j).testBit (8*x.val) = true := by
    intro x
    rw [Nat.testBit_xor]
    cases (row i).testBit (8*x.val) <;> cases (row j).testBit (8*x.val) <;> decide
  simp_rw [eq]
  rw [count _ _ (by omega)]
  simpa only [good, Bool.or_eq_true, beq_iff_eq] using g

-- Four symmetric circulants. Normalize each row at its first
-- column, then discard that column, the last and three rows.
private def array (m a b c d : ℕ) : List ℕ :=
  let s := 256 ^ m
  let neg := fun x => mask m - x
  let join := fun w x y z =>
    let r := w + s * (x + s * (y + s * z))
    (if r % 2 = 0 then r else mask (4*m) - r) / 256
  ((List.range m).flatMap fun j =>
    let rotate := fun x => (x + s * x) / 256^j % s
    let A := rotate a
    let B := rotate b
    let C := rotate c
    let D := rotate d
    [join A B C D, join (neg B) A (neg D) C,
     join (neg C) D A (neg B), join (neg D) (neg C) B A]).take (4*m-3)

private theorem case19 : Codes 19 :=
  certify 19 (array 19
    0x1010000010000000000000000010000010100
    0x1010100000001010101010100000001010100
    0x10001010001000101000100010100010000
    0x1000000010101000101000101010000000100) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case21 : Codes 21 :=
  certify 21 (array 21
    0x10000010100000000000000000000010100000100
    0x10000010001010000010100000101000100000100
    0x101010100010000000000000100010101010000
    0x10000000100010101000001010100010000000100) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case23 : Codes 23 :=
  certify 23 (array 23
    0x101000100010000000000000000000001000100010100
    0x101000101000000010101010101000000010100010100
    0x101000001000100010000000001000100010000010100
    0x10101000001010000000001010000010101000000) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case25 : Codes 25 :=
  certify 25 (array 25
    0x1000001010100000000000000000000000001010100000100
    0x10100010100000100010101010001000001010001010000
    0x1000101010001010100000000000001010100010101000100
    0x1000101000100000101000000000101000001000101000100) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case27 : Codes 27 :=
  certify 27 (array 27
    0x10101000101010001010001000001000101000101010001010100
    0x10101010001000000010101000001010100000001000101010100
    0x10001010101010000010000000000000100000101010101000100
    0x100010100010100000001010101000000010100010100010000) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case29 : Codes 29 :=
  certify 29 (array 29
    0x1000001000000010101000000000000010101000000010000010000
    0x100010100010000000000010100000101000000000001000101000100
    0x1000100000101010100010100000101000101010100000100010000
    0x1000100000000010100010101010101000101000000000100010000) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case31 : Codes 31 :=
  certify 31 (array 31
    0x1010000000100010001010000000000000000010100010001000000010100
    0x1010100000100000000000101000000000101000000000001000001010100
    0x1000000000101010101000101010000010101000101010101000000000100
    0x10001010000010001000101000101000101000100010000010100010000) (by decide) (by decide +kernel) (by decide +kernel)

private theorem case33 : Codes 33 :=
  certify 33 (array 33
    0x101010100010101010100010001000001000100010101010100010101010000
    0x101010101000100010000000101000001010000000100010001010101010000
    0x10001010000000000010100010101000001010100010100000000000101000100
    0x100000100000100000101010100010100010101010000010000010000010000) (by decide) (by decide +kernel) (by decide +kernel)

end PuncturedCodes

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro m h₁ h₂ ho
  have cases_m : m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31 ∨ m = 33 := by omega
  rcases cases_m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PuncturedCodes.case19
  · exact PuncturedCodes.case21
  · exact PuncturedCodes.case23
  · exact PuncturedCodes.case25
  · exact PuncturedCodes.case27
  · exact PuncturedCodes.case29
  · exact PuncturedCodes.case31
  · exact PuncturedCodes.case33
