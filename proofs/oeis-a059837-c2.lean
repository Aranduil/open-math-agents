import OMAStatements.S_oeis_a059837_c2
import Mathlib.Tactic

open OMA.S_oeis_a059837_c2

private theorem scaled (j k l : ℕ) (hk : j / 2 = k) (hs : j = k + l) :
    diagonal j * (k.factorial : ℤ) * (l.factorial : ℤ) = (j.factorial : ℤ) ^ 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ j by omega)
  have hsub : j - k = l := by omega
  rw [hsub] at h
  have hc := congrArg (fun a : ℕ => (a : ℤ)) h
  push_cast at hc
  unfold diagonal
  rw [hk]
  linear_combination (j.factorial : ℤ) * hc

private theorem advance (a b f g r m F : ℤ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (ha : a * f * g = F ^ 2) (hb : b * f * (r * g) = (m * F) ^ 2) :
    b * r = m ^ 2 * a := by
  apply mul_right_cancel₀ (mul_ne_zero hf hg)
  linear_combination hb - m ^ 2 * ha

private theorem odd_step (k : ℕ) :
    diagonal (2*k+1) * ((k : ℤ)+1) = (2*(k : ℤ)+1)^2 * diagonal (2*k) := by
  have ha := scaled (2*k) k k (by omega) (by omega)
  have hb := scaled (2*k+1) k (k+1) (by omega) (by omega)
  rw [Nat.factorial_succ k, Nat.factorial_succ (2*k)] at hb
  push_cast at hb
  exact advance _ _ _ _ _ _ _ (by positivity) (by positivity) ha hb

private theorem even_step (k : ℕ) :
    diagonal (2*k+2) = 4*((k : ℤ)+1) * diagonal (2*k+1) := by
  have ha := scaled (2*k+1) (k+1-1) (k+1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at ha
  have hb := scaled (2*k+2) (k+1) (k+1) (by omega) (by omega)
  rw [show 2*k+2 = (2*k+1)+1 by omega, Nat.factorial_succ (2*k+1)] at hb
  rw [show 2*k+1+1 = 2*k+2 by omega] at hb
  have hf : ((k+1).factorial : ℤ) = ((k : ℤ)+1) * (k.factorial : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hb' : diagonal (2*k+2) * ((k+1).factorial : ℤ) *
      (((k : ℤ)+1) * (k.factorial : ℤ)) =
      ((2*(k : ℤ)+1+1) * ((2*k+1).factorial : ℤ)) ^ 2 := by
    rw [← hf]
    push_cast at hb
    exact hb
  have ha' : diagonal (2*k+1) * ((k+1).factorial : ℤ) * (k.factorial : ℤ) =
      ((2*k+1).factorial : ℤ)^2 := by
    linear_combination ha
  have h := advance _ _ _ _ _ _ _ (by positivity) (by positivity) ha' hb'
  apply mul_right_cancel₀ (show (k : ℤ)+1 ≠ 0 by positivity)
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a059837_c2.main := by
  intro t
  dsimp only
  let k := t / 2
  have ht : t = 2*k ∨ t = 2*k+1 := by dsimp [k]; omega
  rcases ht with ht | ht
  · rw [ht]
    push_cast
    linear_combination (2*(k : ℤ)+3)*even_step k + 8*((k : ℤ)+1)*odd_step k
  · rw [ht, show 2*k+1+2 = 2*(k+1)+1 by omega]
    push_cast
    have h := odd_step (k+1)
    rw [show 2*(k+1) = 2*k+2 by omega] at h
    push_cast at h
    linear_combination 2*h + 4*(2*(k : ℤ)+3)*((k : ℤ)+1)*even_step k
