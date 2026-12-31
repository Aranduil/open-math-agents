import OMAReductions.R_wp_weight_monodromy_conjecture_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open scoped Padic

noncomputable section

namespace FiltrationPerturbation

variable {ℓ d : ℕ} [Fact ℓ.Prime]
  {M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)}
  {N T : Module.End ℚ_[ℓ] (Coordinates ℓ d)}

theorem lowerPowers
    (h : ∀ j x, x ∈ M j → N x ∈ M (j - 2))
    (k : ℕ) (j : ℤ) (x : Coordinates ℓ d) (hx : x ∈ M j) :
    (N ^ k) x ∈ M (j - 2 * (k : ℤ)) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, show j - 2 * ((k + 1 : ℕ) : ℤ) =
      j - 2 * (k : ℤ) - 2 by omega]
    exact h _ _ ih

theorem powerError
    (hN : ∀ j x, x ∈ M j → N x ∈ M (j - 2))
    (hT : ∀ j x, x ∈ M j → T x ∈ M (j - 2))
    (hd : ∀ j x, x ∈ M j → (T - N) x ∈ M (j - 4))
    (k : ℕ) (j : ℤ) (x : Coordinates ℓ d) (hx : x ∈ M j) :
    (T ^ k) x - (N ^ k) x ∈ M (j - 2 * (k : ℤ) - 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := hT _ _ ih
    have b := hd _ _ (lowerPowers hN k j x hx)
    rw [map_sub] at a
    rw [LinearMap.sub_apply] at b
    rw [show j - 2 * (k : ℤ) - 2 - 2 = j - 2 * (k : ℤ) - 4 by omega] at a
    rw [pow_succ', pow_succ' N, Module.End.mul_apply, Module.End.mul_apply,
      show j - 2 * ((k + 1 : ℕ) : ℤ) - 2 = j - 2 * (k : ℤ) - 4 by omega]
    simpa only [sub_add_sub_cancel] using (M _).add_mem a b

end FiltrationPerturbation

open FiltrationPerturbation

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2.H2 := by
  intro ℓ d _ N T M h hd
  obtain ⟨hm, ⟨lo, hi, hlo, hhi⟩, hN, hiso⟩ := h
  have hT : ∀ j x, x ∈ M j → T x ∈ M (j - 2) := by
    intro j x hx
    have a := hm (show j - 4 ≤ j - 2 by omega) (hd j x hx)
    rw [LinearMap.sub_apply] at a
    simpa only [sub_add_cancel] using (M _).add_mem a (hN j x hx)
  refine ⟨?_, hm, ⟨lo, hi, hlo, hhi⟩, hT, ?_⟩
  · let n := (hi - lo).toNat + 1
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro x
    have bound : hi - 2 * (n : ℤ) ≤ lo := by dsimp [n]; omega
    have hy := hm bound (lowerPowers hT n hi x (by simp [hhi]))
    rw [hlo, Submodule.mem_bot] at hy
    exact hy
  · intro k
    have err : ∀ x ∈ M (k : ℤ),
        (T ^ k) x - (N ^ k) x ∈ M (-(k : ℤ) - 1) := by
      intro x hx
      exact hm (show (k : ℤ) - 2 * (k : ℤ) - 2 ≤ -(k : ℤ) - 1 by omega)
        (powerError hN hT hd k _ _ hx)
    obtain ⟨_, hinj, hsurj⟩ := hiso k
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact hm (show (k : ℤ) - 2 * (k : ℤ) ≤ -(k : ℤ) by omega)
        (lowerPowers hT k _ _ hx)
    · intro x hx
      rw [← hinj x hx]
      constructor
      · intro ht
        simpa only [sub_sub_cancel] using (M _).sub_mem ht (err x hx)
      · intro hn
        simpa only [sub_add_cancel] using (M _).add_mem (err x hx) hn
    · intro y hy
      obtain ⟨x, hx, hx'⟩ := hsurj y hy
      refine ⟨x, hx, ?_⟩
      rw [show y - (T ^ k) x = (y - (N ^ k) x) - ((T ^ k) x - (N ^ k) x) by abel]
      exact (M _).sub_mem hx' (err x hx)

end
