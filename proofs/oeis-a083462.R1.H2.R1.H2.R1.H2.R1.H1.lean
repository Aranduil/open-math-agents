import OMAReductions.R_oeis_a083462_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
For each odd exponent from 601 through 1199, either the eighth or the
ninth pair of digits from the ends differs. We check both endpoint
quotients to ensure that adding up to 1000 cannot change the chosen pair.
-/

namespace OMA.A083462Band

open OMA.S_oeis_a083462

private abbrev mismatch (m d i : ℕ) : Prop :=
  i ≤ d ∧
  (m + 1000) / 10 ^ i = m / 10 ^ i ∧
  (m + 1000) / 10 ^ (d - i) = m / 10 ^ (d - i) ∧
  m / 10 ^ i % 10 ≠ m / 10 ^ (d - i) % 10

private abbrev certificate (m d : ℕ) : Prop :=
  10 ^ d ≤ m ∧ m + 1000 < 10 ^ (d + 1) ∧
  (mismatch m d 7 ∨ mismatch m d 8)

-- The estimate for the top digit's index is checked by both power bounds.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checkedBand : ∀ i : Fin 300,
    let e := 601 + 2 * i.val
    certificate (2 ^ e) (e * 30103 / 100000) := by
  decide +kernel

private theorem symmetric {l : List ℕ} {d i : ℕ} (hp : l.reverse = l)
    (hl : l.length = d + 1) (hi : i ≤ d) :
    l.getD i 0 = l.getD (d - i) 0 := by
  have h₁ : i < l.reverse.length := by rw [List.length_reverse]; omega
  have h₂ : d - i < l.length := by omega
  calc
    l.getD i 0 = l.reverse.getD i 0 := by rw [hp]
    _ = l.getD (d - i) 0 := by
      rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂,
        List.getElem_reverse]
      congr 1
      omega

private theorem stable {m n k : ℕ} (hn : n ≤ 1000)
    (h : (m + 1000) / k = m / k) : (n + m) / k = m / k :=
  le_antisymm
    ((Nat.div_le_div_right (show n + m ≤ m + 1000 by omega)).trans h.le)
    (Nat.div_le_div_right (show m ≤ n + m by omega))

private theorem notPal {m n d : ℕ} (hc : certificate m d) (hn : n ≤ 1000) :
    ¬ isPalindrome (n + m) := by
  intro hp
  obtain ⟨lo, hi, bad⟩ := hc
  have hl : (Nat.digits 10 (n + m)).length = d + 1 := by
    have h₁ : d < (Nat.digits 10 (n + m)).length :=
      (Nat.lt_digits_length_iff (by decide : 1 < 10) _).2 (by omega)
    have h₂ : (Nat.digits 10 (n + m)).length ≤ d + 1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 (by omega)
    omega
  have no (i : ℕ) (hx : mismatch m d i) : False := by
    obtain ⟨hi, h₁, h₂, hne⟩ := hx
    have hm := symmetric (l := Nat.digits 10 (n + m)) hp hl hi
    rw [Nat.getD_digits _ _ (by decide : 2 ≤ 10),
      Nat.getD_digits _ _ (by decide : 2 ≤ 10), stable hn h₁, stable hn h₂] at hm
    exact hne hm
  exact bad.elim (no 7) (no 8)

end OMA.A083462Band

open OMA.A083462Band in
theorem OMA.solution : OMA.R_oeis_a083462_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro e n hlo hhi _ hodd hn _
  obtain ⟨k, hk⟩ := hodd
  let i : Fin 300 := ⟨k - 300, by omega⟩
  have hi : 601 + 2 * i.val = e := by dsimp [i]; omega
  have h : certificate (2 ^ e) (e * 30103 / 100000) := by
    rw [← hi]
    exact checkedBand i
  exact notPal h hn
