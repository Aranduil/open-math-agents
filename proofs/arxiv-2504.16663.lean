import OMAStatements.S_arxiv_2504_16663
import Mathlib

open OMA.S_arxiv_2504_16663

theorem OMA.aux_cell_cons {B : Type} [BooleanAlgebra B] {m : ℕ}
    (a : Fin (m + 1) → B) (b : Bool) (ε : Fin m → Bool) :
    (Finset.univ.inf fun i => if (Fin.cons b ε : Fin (m + 1) → Bool) i then a i else (a i)ᶜ)
      = (if b then a 0 else (a 0)ᶜ) ⊓
        (Finset.univ.inf fun i => if ε i then a i.succ else (a i.succ)ᶜ) := by
  apply le_antisymm
  · refine le_inf ?_ (Finset.le_inf fun i _ => ?_)
    · have h := Finset.inf_le (f := fun i => if (Fin.cons b ε : Fin (m + 1) → Bool) i then a i else (a i)ᶜ)
        (Finset.mem_univ (0 : Fin (m + 1)))
      simpa using h
    · have h := Finset.inf_le (f := fun i => if (Fin.cons b ε : Fin (m + 1) → Bool) i then a i else (a i)ᶜ)
        (Finset.mem_univ i.succ)
      simpa using h
  · refine Finset.le_inf fun i _ => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ]
      exact inf_le_right.trans
        (Finset.inf_le (f := fun i : Fin m => if ε i then a i.succ else (a i.succ)ᶜ) (Finset.mem_univ j))

theorem OMA.aux_top {B : Type} [BooleanAlgebra B] (y : B) :
    ∀ (m : ℕ) (a : Fin m → B),
      (∀ ε : Fin m → Bool, (Finset.univ.inf fun i => if ε i then a i else (a i)ᶜ) ≤ y) →
      ⊤ ≤ y := by
  intro m
  induction m with
  | zero =>
    intro a h
    have h0 := h (fun i => true)
    simpa using h0
  | succ m ih =>
    intro a h
    apply ih (fun i => a i.succ)
    intro ε
    have h1 := h (Fin.cons true ε)
    have h2 := h (Fin.cons false ε)
    rw [OMA.aux_cell_cons] at h1 h2
    simp only [if_true] at h1
    simp only [Bool.false_eq_true, if_false] at h2
    have h3 := sup_le h1 h2
    rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq] at h3
    exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  intro B _ n a x
  constructor
  · intro hx
    have hP : ∀ ε : Fin (n + 1) → Bool, cell a ε ≤ x ∨ cell a ε ≤ xᶜ := by
      refine BooleanSubalgebra.closure_bot_sup_induction
        (p := fun x _ => ∀ ε : Fin (n + 1) → Bool, cell a ε ≤ x ∨ cell a ε ≤ xᶜ)
        ?_ ?_ ?_ ?_ hx
      · rintro y ⟨i, rfl⟩ ε
        have h : cell a ε ≤ if ε i then a i else (a i)ᶜ :=
          Finset.inf_le (f := fun i => if ε i then a i else (a i)ᶜ) (Finset.mem_univ i)
        cases hε : ε i
        · right
          simpa [hε] using h
        · left
          simpa [hε] using h
      · intro ε
        right
        simp
      · intro y _ z _ hy hz ε
        rcases hy ε with h | h
        · exact Or.inl (le_trans h le_sup_left)
        rcases hz ε with h' | h'
        · exact Or.inl (le_trans h' le_sup_right)
        right
        rw [compl_sup]
        exact le_inf h h'
      · intro y _ hy ε
        rw [compl_compl]
        exact (hy ε).symm
    classical
    refine ⟨Finset.univ.filter (fun ε => cell a ε ≤ x), ?_⟩
    apply le_antisymm
    · have htop : ⊤ ≤ (Finset.univ.filter (fun ε => cell a ε ≤ x)).sup (cell a) ⊔ xᶜ := by
        apply OMA.aux_top _ (n + 1) a
        intro ε
        change cell a ε ≤ _
        rcases hP ε with h | h
        · exact le_trans (Finset.le_sup (f := cell a)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ ε, h⟩)) le_sup_left
        · exact le_trans h le_sup_right
      calc x = x ⊓ ⊤ := (inf_top_eq x).symm
        _ ≤ x ⊓ ((Finset.univ.filter (fun ε => cell a ε ≤ x)).sup (cell a) ⊔ xᶜ) :=
          inf_le_inf_left x htop
        _ = x ⊓ (Finset.univ.filter (fun ε => cell a ε ≤ x)).sup (cell a) := by
          rw [inf_sup_left, inf_compl_eq_bot, sup_bot_eq]
        _ ≤ _ := inf_le_right
    · exact Finset.sup_le fun ε h => (Finset.mem_filter.mp h).2
  · rintro ⟨s, rfl⟩
    have hgen : ∀ i, a i ∈ BooleanSubalgebra.closure (Set.range a) :=
      fun i => BooleanSubalgebra.subset_closure ⟨i, rfl⟩
    have hcell : ∀ ε, cell a ε ∈ BooleanSubalgebra.closure (Set.range a) := by
      intro ε
      unfold cell
      refine Finset.inf_induction BooleanSubalgebra.top_mem
        (fun y hy z hz => BooleanSubalgebra.inf_mem hy hz) (fun i _ => ?_)
      split
      · exact hgen i
      · exact BooleanSubalgebra.compl_mem (hgen i)
    exact Finset.sup_induction BooleanSubalgebra.bot_mem
      (fun y hy z hz => BooleanSubalgebra.sup_mem hy hz) (fun ε _ => hcell ε)
