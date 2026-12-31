import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1
import Mathlib
open List

namespace WiefMidRange

/-- Test for one `q`: `q ^ 2` does not divide `2 ^ (q - 1) - 1`. -/
def good (q : ℕ) : Bool :=
  (2 ^ (q - 1) - 1) % (q ^ 2) != 0

theorem ckd1 (ν0 : _) (h : (range' ν0 2048).all good = true := by decide +kernel) :
    (range' ν0 2048).all good = true := h

def chunk0 := ckd1 8193
def chunk1 := ckd1 10241
def chunk2 := ckd1 12289
def chunk3 := ckd1 14337
def chunk4 := ckd1 16385
def chunk5 := ckd1 18433
def chunk6 := ckd1 20481
def chunk7 := ckd1 22529
def chunk8 := ckd1 24577
def chunk9 := ckd1 26625
def chunk10 := ckd1 28673
def chunk11 := ckd1 30721
def chunk12 := ckd1 32769
def chunk13 := ckd1 34817
def chunk14 := ckd1 36865
def chunk15 := ckd1 38913
def chunk16 := ckd1 40961
def chunk17 := ckd1 43009
def chunk18 := ckd1 45057
def chunk19 := ckd1 47105
def chunk20 := ckd1 49153
def chunk21 := ckd1 51201
def chunk22 := ckd1 53249
def chunk23 := ckd1 55297
def chunk24 := ckd1 57345
def chunk25 := ckd1 59393
def chunk26 := ckd1 61441
def chunk27 := ckd1 63489

theorem all_good (q : ℕ) (hlo : 8192 < q) (hq : q ≤ 65536) : good q = true := by
  rcases Nat.lt_or_ge q 10241 with h0 | h0
  · exact all_eq_true.mp chunk0 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 12289 with h1 | h1
  · exact all_eq_true.mp chunk1 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 14337 with h2 | h2
  · exact all_eq_true.mp chunk2 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 16385 with h3 | h3
  · exact all_eq_true.mp chunk3 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 18433 with h4 | h4
  · exact all_eq_true.mp chunk4 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 20481 with h5 | h5
  · exact all_eq_true.mp chunk5 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 22529 with h6 | h6
  · exact all_eq_true.mp chunk6 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 24577 with h7 | h7
  · exact all_eq_true.mp chunk7 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 26625 with h8 | h8
  · exact all_eq_true.mp chunk8 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 28673 with h9 | h9
  · exact all_eq_true.mp chunk9 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 30721 with h10 | h10
  · exact all_eq_true.mp chunk10 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 32769 with h11 | h11
  · exact all_eq_true.mp chunk11 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 34817 with h12 | h12
  · exact all_eq_true.mp chunk12 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 36865 with h13 | h13
  · exact all_eq_true.mp chunk13 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 38913 with h14 | h14
  · exact all_eq_true.mp chunk14 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 40961 with h15 | h15
  · exact all_eq_true.mp chunk15 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 43009 with h16 | h16
  · exact all_eq_true.mp chunk16 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 45057 with h17 | h17
  · exact all_eq_true.mp chunk17 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 47105 with h18 | h18
  · exact all_eq_true.mp chunk18 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 49153 with h19 | h19
  · exact all_eq_true.mp chunk19 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 51201 with h20 | h20
  · exact all_eq_true.mp chunk20 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 53249 with h21 | h21
  · exact all_eq_true.mp chunk21 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 55297 with h22 | h22
  · exact all_eq_true.mp chunk22 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 57345 with h23 | h23
  · exact all_eq_true.mp chunk23 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 59393 with h24 | h24
  · exact all_eq_true.mp chunk24 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 61441 with h25 | h25
  · exact all_eq_true.mp chunk25 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 63489 with h26 | h26
  · exact all_eq_true.mp chunk26 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))
  exact all_eq_true.mp chunk27 q (by first | exact mem_range'_1.2 ⟨by omega, by omega⟩ | (simp; omega))

end WiefMidRange

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H2
  intro q hlo hq _ _ hdvd
  have hm : (2 ^ (q - 1) - 1) % (q ^ 2) = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hg : WiefMidRange.good q = true := WiefMidRange.all_good q hlo hq
  simp [WiefMidRange.good, hm] at hg
