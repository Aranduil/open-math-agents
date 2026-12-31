import OMAStatements.S_mo_507706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  classical
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have h2 : (2 : K) ≠ 0 := by
    intro h; apply h1; linear_combination h3 - h
  have h21 : (2 : K) ≠ 1 := by
    intro h; apply h1; linear_combination h
  have hx : ∀ y : K, y ^ 3 - y = 0 → y = 0 ∨ y = 1 ∨ y = 2 := by
    intro y hy
    have : y * ((y - 1) * (y - 2)) = 0 := by
      linear_combination hy - (y ^ 2 - y) * h3
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  constructor
  · rintro ⟨x, hadj, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if x v = 0 then (0 : Fin 3) else if x v = 1 then 1 else 2) ?_⟩
    intro u v huv
    have h := hadj u v huv
    rcases hx _ (hf u) with hu | hu | hu <;> rcases hx _ (hf v) with hv | hv | hv <;>
      simp only [hu, hv] at h ⊢ <;> simp_all
  · rintro ⟨c⟩
    have key : ∀ a b : Fin 3, a ≠ b → (((a.val : ℕ) : K) - ((b.val : ℕ) : K) - 1) * (((a.val : ℕ) : K) - ((b.val : ℕ) : K) - 2) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
        first | ring1 | (left; linear_combination (-1 : K) * h3) | (right; linear_combination (-1 : K) * h3) | (right; linear_combination (1 : K) * h3) | (left; linear_combination (1 : K) * h3)
    have key2 : ∀ a : Fin 3, (((a.val : ℕ) : K)) ^ 3 - ((a.val : ℕ) : K) = 0 := by
      intro a
      fin_cases a <;> simp <;> first | ring1 | linear_combination 2 * h3
    exact ⟨fun v => ((c v : Fin 3).val : K), fun u v huv => key _ _ (c.valid huv), fun v => key2 _⟩
