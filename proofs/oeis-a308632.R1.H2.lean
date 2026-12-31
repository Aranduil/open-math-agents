import OMAReductions.R_oeis_a308632_R1

-- Step oeis-a308632.R1.H2
-- Credit: @charlesbreeze
-- Gemini Neon drafted this proof. GPT-6 repaired the two injectivity steps and verified it.
-- Credit: @thatoneguy006 for the reduction and the parity construction.
-- Source: https://lefttosolve.com/r/187360
-- Credit: Sudharsan Rajendiran and Dmitry Kamenetsky.
-- Source: https://oeis.org/A308632

section

open Finset OMA.S_oeis_a308632

private lemma coexist_parity (n : ℕ) : Coexist n (n / 2 * ((n + 1) / 4)) (n / 2 * ((n + 1) / 4)) := by
  let e (a m : ℕ) (h : 2 * m + a ≤ n + 1) : Fin m ↪ Fin n :=
    ⟨fun i => ⟨2 * i + a, by omega⟩,
      show Function.Injective _ from fun i j h => by simpa [Fin.ext_iff] using h⟩
  refine ⟨univ.map (e 0 (n / 2) (by omega)) ×ˢ univ.map (e 0 ((n + 1) / 4) (by omega)),
    univ.map (e 1 (n / 2) (by omega)) ×ˢ univ.map (e (2 * ((n + 1) / 4)) ((n + 1) / 4) (by omega)),
    by simp, by simp, ?_⟩
  simp [OnLine, e, Fin.ext_iff]
  intros
  omega

theorem OMA.solution : OMA.R_oeis_a308632_R1.H2 := by
  intro n hn
  have hle : n / 2 * ((n + 1) / 4) ≤ A250000 n :=
    le_csSup ⟨_, fun m ⟨W, _, h, _⟩ => h ▸ W.card_le_univ⟩ (coexist_parity n)
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have : 2 ≤ k := by omega
  rw [show (4 * k + r) / 2 = 2 * k + r / 2 by omega,
    show (4 * k + r + 1) / 4 = k + (r + 1) / 4 by omega] at hle
  interval_cases r <;> norm_num at hle ⊢ <;> constructor <;> nlinarith

end
