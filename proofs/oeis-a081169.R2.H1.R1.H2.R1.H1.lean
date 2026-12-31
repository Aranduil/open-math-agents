import OMAReductions.R_oeis_a081169_R2_H1_R1_H2_R1

-- Step oeis-a081169.R2.H1.R1.H2.R1.H1: fast strong-induction descent certificate for m <= 300.
-- Even m drops in 1 step, m ≡ 3 (mod 4) drops in 3 steps, and the 72 remaining m ≡ 1 (mod 4)
-- outside {1, 5, 17} drop strictly below m within 75 steps (checked via lazy-ite recursion).

namespace OMA.Sol081169R2_H1

open OMA.S_oeis_a081169

private theorem closed : ∀ x ∈ loopEntries, tmap x ∈ loopEntries := by decide

private theorem iter_in (x : ℕ) (hx : x ∈ loopEntries) : ∀ k, tmap^[k] x ∈ loopEntries := by
  intro k
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (closed x hx)

private theorem tmap_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ tmap x := by
  unfold tmap
  split_ifs <;> omega

private theorem iter_pos {x : ℕ} (hx : 1 ≤ x) : ∀ k, 1 ≤ tmap^[k] x := by
  intro k
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (tmap_pos hx)

private def drop (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => if x < m then true else drop m f (tmap x)

private theorem drop_spec (m : ℕ) : ∀ f x, drop m f x = true → ∃ k, tmap^[k] x < m := by
  intro f
  induction f with
  | zero => intro x h; simp [drop] at h
  | succ f ih =>
    intro x h
    unfold drop at h
    split_ifs at h with hlt
    · exact ⟨0, hlt⟩
    · obtain ⟨k, hk⟩ := ih (tmap x) h
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

private def checkMod1 : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let m := 4 * j + 1
    if m == 1 || m == 5 || m == 17 then checkMod1 j
    else if drop m 75 (tmap m) then checkMod1 j
    else false

private theorem checkMod1_ok : checkMod1 75 = true := by decide

private theorem checkMod1_spec : ∀ n j, checkMod1 n = true → j < n →
    let m := 4 * j + 1
    m = 1 ∨ m = 5 ∨ m = 17 ∨ drop m 75 (tmap m) = true := by
  intro n
  induction n with
  | zero => intro j _ hj; omega
  | succ n ih =>
    intro j h hj
    unfold checkMod1 at h
    dsimp only at h
    by_cases hjn : j = n
    · subst hjn
      split_ifs at h with h1 h2
      · simp only [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with (h1 | h5) | h17
        · exact Or.inl h1
        · exact Or.inr (Or.inl h5)
        · exact Or.inr (Or.inr (Or.inl h17))
      · exact Or.inr (Or.inr (Or.inr h2))
    · split_ifs at h with h1 h2
      · exact ih j h (by omega)
      · exact ih j h (by omega)

private theorem reaches_loop : ∀ m : ℕ, m ≤ 300 → 1 ≤ m → ∃ k, tmap^[k] m ∈ loopEntries := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h1
    by_cases h2 : m % 2 = 0
    · have hlt : tmap m < m := by unfold tmap; simp [h2]; omega
      have hpos : 1 ≤ tmap m := tmap_pos h1
      obtain ⟨k, hk⟩ := ih (tmap m) hlt (by omega) hpos
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    · by_cases h4 : m % 4 = 3
      · have h1m : tmap m = 3 * m - 1 := by unfold tmap; simp [h2]
        have h2m : tmap (3 * m - 1) = (3 * m - 1) / 2 := by
          unfold tmap; have : (3 * m - 1) % 2 = 0 := by omega
          simp [this]
        have h3m : tmap ((3 * m - 1) / 2) = (3 * m - 1) / 4 := by
          unfold tmap; have : ((3 * m - 1) / 2) % 2 = 0 := by omega
          simp [this]; omega
        have hlt : (3 * m - 1) / 4 < m := by omega
        have hpos : 1 ≤ (3 * m - 1) / 4 := by omega
        obtain ⟨k, hk⟩ := ih ((3 * m - 1) / 4) hlt (by omega) hpos
        refine ⟨k + 3, ?_⟩
        rw [Function.iterate_succ_apply, h1m, Function.iterate_succ_apply, h2m,
            Function.iterate_succ_apply, h3m]
        exact hk
      · have hm4 : m % 4 = 1 := by omega
        have hj : m / 4 < 75 := by omega
        have hmj : 4 * (m / 4) + 1 = m := by omega
        have hspec := checkMod1_spec 75 (m / 4) checkMod1_ok hj
        dsimp only at hspec
        rw [hmj] at hspec
        rcases hspec with rfl | rfl | rfl | hdrop
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · obtain ⟨d, hd⟩ := drop_spec m 75 (tmap m) hdrop
          have hpos : 1 ≤ tmap^[d] (tmap m) := iter_pos (tmap_pos h1) d
          obtain ⟨k, hk⟩ := ih _ hd (by omega) hpos
          refine ⟨k + d + 1, ?_⟩
          rw [show k + d + 1 = (k + d) + 1 by omega, Function.iterate_succ_apply,
              Function.iterate_add_apply]
          exact hk

private theorem iter_mul_fixed {m p : ℕ} (hfix : tmap^[p] m = m) : ∀ j, tmap^[j * p] m = m := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hfix, ih]

end OMA.Sol081169R2_H1

open OMA.S_oeis_a081169 OMA.Sol081169R2_H1 in
theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H2_R1.H1 := by
  intro m p hm h1 hp heq
  obtain ⟨k, hk⟩ := reaches_loop m hm h1
  have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  have hfixed : tmap^[k * p] m = m := iter_mul_fixed heq k
  rw [← hfixed, show k * p = (k * p - k) + k by omega, Function.iterate_add_apply]
  exact iter_in _ hk (k * p - k)
