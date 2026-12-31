import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos810.erdos_810.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos810.erdos_810.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- Credit: @s618392
-- H1 := ∀ (α : Type) [Fintype α] [DecidableEq α] (M n b m d : ℕ)     (T : Finset α) (P : Fin M → Finset α) (x y : α → Fin n)     (C : Fin n → Fin b) (J : Fin n → Fin m),     0 < d → (∀ i j, C i = C j → J i = J j → i = j) →     Set.InjOn (fun e => (x e, y e)) (↑T) →     (∀ t, P t ⊆ T ∧ Set.InjOn y (↑(P t))) →     (∀ e ∈ T, (∑ t, if e ∈ P t then 1 else 0 : ℕ) = d) →     ∃ (A : Finset (Fin (d * m) × Fin n × Fin n))       (f : Fin (d * m) × Fin n × Fin n → Fin (d * m) × Fin n × Fin n),       Set.InjOn f (↑A) ∧       ∀ Z : Fin n → Fin n → Fin n → Fin n → ℤ,         (∑ t, ∑ e ∈ P t, ∑ w ∈ P t,           if C (y e) = C (y w) then Z (x e) (y w) (x w) (y e) else 0) =         ∑ a ∈ A, Z a.2.1 a.2.2 (f a).2.1 (f a).2.2

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  -- The reduction file itself proves this hypothesis as theorem local_pairs (by the
  -- reduction author @surjray); the step is closed by citing it.
  exact?
