import OMAStatements.S_oeis_a107750_c2

open OMA.S_oeis_a107750_c2

private theorem digits_step (k r : ℕ) (hk : 0 < k) (hr : r < 2) :
    Nat.digits 2 (2*k+r) = r :: Nat.digits 2 k := by
  rw [Nat.digits_eq_cons_digits_div (by omega : 2 ≤ 2) (by omega : 2*k+r ≠ 0)]
  rw [show (2*k+r)%2 = r by omega, show (2*k+r)/2 = k by omega]

private theorem z_even (k : ℕ) (hk : 0 < k) : zeros (2*k) = zeros k + 1 := by
  rw [show 2*k = 2*k+0 by omega]
  unfold zeros
  rw [if_neg (by omega), if_neg (by omega), digits_step k 0 hk (by omega)]
  simp [List.count_cons]

private theorem z_odd (k : ℕ) (hk : 0 < k) : zeros (2*k+1) = zeros k := by
  unfold zeros
  rw [if_neg (by omega), if_neg (by omega), digits_step k 1 hk (by omega)]
  rfl

private theorem z_step (k : ℕ) : zeros k ≤ zeros (k+1)+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> decide
    · by_cases h : k % 2 = 0
      · have hp : 0 < k/2 := by omega
        have he : k = 2*(k/2) := by omega
        rw [show zeros k = zeros (k/2)+1 by nth_rw 1 [he]; exact z_even _ hp,
          show zeros (k+1) = zeros (k/2) by
            rw [show k+1 = 2*(k/2)+1 by omega, z_odd _ hp]]
      · have hp : 0 < k/2 := by omega
        rw [show zeros k = zeros (k/2) by
              nth_rw 1 [show k = 2*(k/2)+1 by omega]
              exact z_odd _ hp,
            show zeros (k+1) = zeros (k/2+1)+1 by
              rw [show k+1 = 2*(k/2+1) by omega, z_even _ (by omega)]]
        have := ih (k/2) (by omega)
        omega

private theorem choose_next (n m : ℕ) (hlt : a n < m)
    (hne : zeros m ≠ zeros (a n))
    (hskip : ∀ k, a n < k → k < m → zeros k = zeros (a n)) :
    a (n+1) = m := by
  rw [a]
  have hm : m ∈ {k | a n < k ∧ zeros k ≠ zeros (a n)} := ⟨hlt, hne⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hm)
  apply le_csInf ⟨m, hm⟩
  intro k hk
  change a n < k ∧ zeros k ≠ zeros (a n) at hk
  by_contra! h
  exact hk.2 (hskip k hk.1 h)

private theorem next_one (n m : ℕ) (ha : a n = m)
    (hz : zeros (m+1) ≠ zeros m) : a (n+1) = m+1 := by
  apply choose_next n (m+1) <;> rw [ha]
  · omega
  · exact hz
  · intro k h₁ h₂
    omega

private theorem first_values :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 4 = 4 := by
  have h0 : a 0 = 0 := by rw [a]
  have h1 : a 1 = 1 := next_one 0 0 h0 (by decide)
  have h2 : a 2 = 2 := next_one 1 1 h1 (by decide)
  have h3 : a 3 = 3 := next_one 2 2 h2 (by decide)
  exact ⟨h0,h1,h2,h3,next_one 3 3 h3 (by decide)⟩

private theorem blocks (j : ℕ) :
    a (3*j+4) = 4*j+4 ∧ a (3*j+5) = 4*j+5 ∧ a (3*j+6) = 4*j+7 := by
  suffices ∀ j, a (3*j+4) = 4*j+4 →
      a (3*j+5) = 4*j+5 ∧ a (3*j+6) = 4*j+7 ∧ a (3*(j+1)+4) = 4*(j+1)+4 by
    have h : ∀ j, a (3*j+4) = 4*j+4 := by
      intro j
      induction j with
      | zero => exact first_values.2.2.2.2
      | succ j ih => exact (this j ih).2.2
    exact ⟨h j, (this j (h j)).1, (this j (h j)).2.1⟩
  intro j h
  have ze : zeros (4*j+4) = zeros (2*j+2)+1 := by
    rw [show 4*j+4 = 2*(2*j+2) by omega, z_even _ (by omega)]
  have zo : zeros (4*j+5) = zeros (2*j+2) := by
    rw [show 4*j+5 = 2*(2*j+2)+1 by omega, z_odd _ (by omega)]
  have ze' : zeros (4*j+6) = zeros (2*j+3)+1 := by
    rw [show 4*j+6 = 2*(2*j+3) by omega, z_even _ (by omega)]
  have zo' : zeros (4*j+7) = zeros (2*j+3) := by
    rw [show 4*j+7 = 2*(2*j+3)+1 by omega, z_odd _ (by omega)]
  have hz : zeros (2*j+2) = zeros (2*j+3)+1 := by
    rw [show 2*j+2 = 2*(j+1) by omega, show 2*j+3 = 2*(j+1)+1 by omega,
      z_even _ (by omega), z_odd _ (by omega)]
  have h₁ : a (3*j+5) = 4*j+5 := next_one (3*j+4) (4*j+4) h (by
    change zeros (4*j+5) ≠ zeros (4*j+4)
    omega)
  have h₂ : a (3*j+6) = 4*j+7 := by
    apply choose_next (3*j+5) (4*j+7) <;> rw [h₁]
    · omega
    · omega
    · intro k hk hk'
      rw [show k = 4*j+6 by omega]
      omega
  have hn : zeros (4*j+8) = zeros (j+2)+2 := by
    rw [show 4*j+8 = 2*(2*(j+2)) by omega, z_even _ (by omega), z_even _ (by omega)]
  have hp : zeros (2*j+3) = zeros (j+1) := by
    rw [show 2*j+3 = 2*(j+1)+1 by omega, z_odd _ (by omega)]
  have hs : zeros (j+1) ≤ zeros (j+2)+1 := z_step (j+1)
  have h₃ := next_one (3*j+6) (4*j+7) h₂ (by
    change zeros (4*j+8) ≠ zeros (4*j+7)
    omega)
  exact ⟨h₁,h₂,by
    rw [show 3*(j+1)+4 = 3*j+6+1 by omega, h₃]
    omega⟩

private theorem shift (n : ℕ) (hn : 4 ≤ n) : a (n+3) = a n + 4 := by
  let j := (n-4)/3
  have h := blocks j
  have h' := blocks (j+1)
  have he : n = 3*j+4 ∨ n = 3*j+5 ∨ n = 3*j+6 := by dsimp [j]; omega
  rcases he with he | he | he
  · rw [he,h.1,show 3*j+4+3 = 3*(j+1)+4 by omega,h'.1]; omega
  · rw [he,h.2.1,show 3*j+5+3 = 3*(j+1)+5 by omega,h'.2.1]; omega
  · rw [he,h.2.2,show 3*j+6+3 = 3*(j+1)+6 by omega,h'.2.2]; omega

private theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = a (n-1) + a (n-3) - a (n-4) := by
  have h := shift (n-3) (by omega)
  rw [show n-3+3 = n by omega] at h
  by_cases h7 : n = 7
  · subst n
    have h₆ := (blocks 0).2.2
    have h₃ := first_values.2.2.2.1
    have h₄ := first_values.2.2.2.2
    change a 6 = 7 at h₆
    norm_num at h ⊢
    omega
  · have h' := shift (n-4) (by omega)
    rw [show n-4+3 = n-1 by omega] at h'
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a107750_c2.main := by
  refine ⟨?_, recurrence⟩
  let x : PowerSeries ℤ := PowerSeries.X
  change PowerSeries.mk (fun n => (a n : ℤ)) * ((1-x)^2*(1+x+x^2)) =
    x*(1+x)*(1+x^2-x^3+x^4)
  rw [show (1-x)^2*(1+x+x^2) = 1-x^1-x^3+x^4 by ring,
      show x*(1+x)*(1+x^2-x^3+x^4) = x+x^2+x^3+x^6 by ring]
  ext n
  dsimp [x]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow]
  by_cases hn : n < 7
  · have h₅ := (blocks 0).2.1
    have h₆ := (blocks 0).2.2
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := first_values
    change a 5 = 5 at h₅
    change a 6 = 7 at h₆
    interval_cases n <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  · have h := recurrence n (by omega)
    simp [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 6 by omega, show 1 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega] at *
    omega
