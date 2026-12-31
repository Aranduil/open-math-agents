import OMAReductions.R_oeis_a175403_R3
import Mathlib

-- Credit: @retiredrats
-- Source: https://oeis.org/A175403

namespace ResidueOrbit

def iter5 (b m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (b%m) fun _ v => v^5 % m

theorem iter5_ok (b m k : ℕ) : b^(5^k) % m = iter5 b m k := by
  induction k with
  | zero => simp [iter5]
  | succ k ih =>
    change _ = (iter5 b m k)^5 % m
    rw [Nat.pow_succ (5:ℕ),pow_mul,Nat.pow_mod (b^(5^k)),ih]

-- Each residue has a zero digit at an actual position within the window.
def cert (w z : ℕ) (rs : List ℕ) : Prop :=
  z ∈ rs ∧ ∀ a ∈ rs, a*z % 10^w ∈ rs ∧ ∃ j : Fin w, (a/10^j.val)%10 = 0

theorem hit {b d e w z : ℕ} {rs : List ℕ}
    (base : b^d % 10^w = z) (tab : cert w z rs) (size : w ≤ 17)
    (pos : 0 < e) (mul : d ∣ e) : ∃ j : ℕ, j < 17 ∧ (b^e / 10^j)%10 = 0 := by
  have mem : b^e % 10^w ∈ rs := by
    obtain ⟨t,rfl⟩ := mul
    cases t with
    | zero => simp at pos
    | succ t =>
      clear pos
      induction t with
      | zero => rw [show d * (0+1) = d by omega,base]; exact tab.1
      | succ t ih =>
        rw [Nat.mul_succ _ (t+1),pow_add,Nat.mul_mod,base]
        exact (tab.2 _ ih).1
  obtain ⟨j,h⟩ := (tab.2 _ mem).2
  refine ⟨j.val,lt_of_lt_of_le j.isLt size,?_⟩
  have hd : 10^j.val * 10 ∣ (10:ℕ)^w := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 j.isLt
  rwa [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self] at h

theorem test2_5 (e : ℕ) (hp : 0 < e) (hd : 1250 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (2^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 90624) (rs := [90624, 9376]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test8_5 (e : ℕ) (hp : 0 < e) (hd : 1250 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (8^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 90624) (rs := [90624, 9376]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test2_17 (e : ℕ) (hp : 0 < e) (hd : 5^16 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (2^e / 10^j)%10 = 0 := by
  apply hit (w := 17) (z := 3263499879186432) (rs := [3263499879186432, 56259918212890624, 96736500120813568, 43740081787109376]) _ _ (by decide) hp hd
  · rw [iter5_ok]; decide +kernel
  · unfold cert; decide +kernel

theorem test8_17 (e : ℕ) (hp : 0 < e) (hd : 5^16 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (8^e / 10^j)%10 = 0 := by
  apply hit (w := 17) (z := 96736500120813568) (rs := [96736500120813568, 56259918212890624, 3263499879186432, 43740081787109376]) _ _ (by decide) hp hd
  · rw [iter5_ok]; decide +kernel
  · unfold cert; decide +kernel

theorem test3_2 (e : ℕ) (hp : 0 < e) (hd : 20 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (3^e / 10^j)%10 = 0 := by
  apply hit (w := 2) (z := 1) (rs := [1]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test4_5 (e : ℕ) (hp : 0 < e) (hd : 625 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (4^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 90624) (rs := [90624, 9376]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test6_5 (e : ℕ) (hp : 0 < e) (hd : 625 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (6^e / 10^j)%10 = 0 := by
  apply hit (w := 5) (z := 9376) (rs := [9376]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test5_4 (e : ℕ) (hp : 0 < e) (hd : 4 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (5^e / 10^j)%10 = 0 := by
  apply hit (w := 4) (z := 625) (rs := [625]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test7_2 (e : ℕ) (hp : 0 < e) (hd : 4 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (7^e / 10^j)%10 = 0 := by
  apply hit (w := 2) (z := 1) (rs := [1]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem test9_2 (e : ℕ) (hp : 0 < e) (hd : 10 ∣ e) :
    ∃ j : ℕ, j < 17 ∧ (9^e / 10^j)%10 = 0 := by
  apply hit (w := 2) (z := 1) (rs := [1]) _ _ (by decide) hp hd
  · decide +kernel
  · unfold cert; decide +kernel

theorem classified (b e : ℕ) (hp : 0 < e)
    (h : ((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) : ∃ j : ℕ, j < 17 ∧ (b^e / 10^j)%10 = 0 := by
  rcases h with ⟨hb,h⟩|⟨rfl,h⟩|⟨hb,h⟩|⟨hb,h⟩|⟨rfl,h⟩
  · rcases hb with rfl|rfl <;> rcases h with hd|hd
    · exact test2_5 e hp hd
    · exact test2_17 e hp hd
    · exact test8_5 e hp hd
    · exact test8_17 e hp hd
  · exact test3_2 e hp h
  · rcases hb with rfl|rfl
    · exact test4_5 e hp h
    · exact test6_5 e hp h
  · rcases hb with rfl|rfl
    · exact test5_4 e hp h
    · exact test7_2 e hp h
  · exact test9_2 e hp h

end ResidueOrbit

theorem OMA.solution : OMA.R_oeis_a175403_R3.H2 := by
  intro b e hb he h
  obtain ⟨j,hj,hz⟩ := ResidueOrbit.classified b e (by omega) h
  apply OMA.R_oeis_a175403_R3.digit_finishes _ j _ hz
  calc
    10^(j+1) ≤ (10:ℕ)^17 := Nat.pow_le_pow_right (by decide) hj
    _ ≤ 2^64 := by decide +kernel
    _ ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ b^e := Nat.pow_le_pow_left hb e
