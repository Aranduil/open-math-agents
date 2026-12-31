import OMAReductions.R_arxiv_2502_10147_c2_R1
import Mathlib.Data.Finset.Card

open OMA.S_arxiv_2502_10147_c2

private lemma single_step_bot {n k : ℕ} (s t : (⊥ : SimpleGraph (Fin n)).Coloring (Fin k))
    (u : Fin n) (hne : s u ≠ t u) :
    ∃ s' : (⊥ : SimpleGraph (Fin n)).Coloring (Fin k),
      IsKempeChange ⊥ s s' ∧ s' u = t u ∧ ∀ v ≠ u, s' v = s v := by
  let f : Fin n → Fin k := fun v => if v = u then t u else s v
  let s' : (⊥ : SimpleGraph (Fin n)).Coloring (Fin k) :=
    SimpleGraph.Coloring.mk f (fun {a b} hab => by exact False.elim hab)
  refine ⟨s', ?_, ?_, ?_⟩
  · refine ⟨s u, t u, hne, ⟨u, Or.inl rfl⟩, fun v => ?_⟩
    by_cases hv : v = u
    · subst hv
      constructor
      · intro _
        change f v = Equiv.swap (s v) (t v) (s v)
        simp [f, Equiv.swap_apply_left]
      · intro hnot
        exact absurd ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩ hnot
    · constructor
      · rintro ⟨hmem, hreach⟩
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact absurd rfl hv
        | cons hadj _ => exact False.elim hadj
      · intro _
        change f v = s v
        simp [f, hv]
  · change f u = t u
    simp [f]
  · intro v hv
    change f v = s v
    simp [f, hv]

theorem OMA.solution : OMA.R_arxiv_2502_10147_c2_R1.H2 := by
  intro n k source target
  classical
  have haux : ∀ (m : ℕ) (s : (⊥ : SimpleGraph (Fin n)).Coloring (Fin k)),
      (Finset.univ.filter fun v : Fin n => s v ≠ target v).card = m →
      Relation.ReflTransGen (IsKempeChange ⊥) s target := by
    intro m
    induction m with
    | zero =>
      intro s hcard
      have heq : s = target := by
        ext v
        by_contra hne
        have hmem : v ∈ Finset.univ.filter fun w : Fin n => s w ≠ target w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun h => hne (congrArg Fin.val h)⟩
        rw [Finset.card_eq_zero.mp hcard] at hmem
        simp at hmem
      rw [heq]
    | succ m ih =>
      intro s hcard
      have hne_set : (Finset.univ.filter fun v : Fin n => s v ≠ target v).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne_set
      have hne : s u ≠ target u := (Finset.mem_filter.mp hu).2
      obtain ⟨s', hstep, hsu, hother⟩ := single_step_bot s target u hne
      have hfilt : (Finset.univ.filter fun v : Fin n => s' v ≠ target v) =
          (Finset.univ.filter fun v : Fin n => s v ≠ target v).erase u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hv : v = u
        · subst hv
          simp [hsu]
        · simp [hv, hother v hv]
      have hcard' : (Finset.univ.filter fun v : Fin n => s' v ≠ target v).card = m := by
        rw [hfilt, Finset.card_erase_of_mem hu, hcard]
        omega
      exact Relation.ReflTransGen.head hstep (ih s' hcard')
  exact haux _ source rfl
