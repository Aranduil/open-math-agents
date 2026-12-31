import OMAReductions.R_mo_401753_R1_H1_R2

-- Credit: @charlesbreeze
-- Credit: @TheBeems (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406754
-- Source: https://mathoverflow.net/questions/401753 (Roland Bacher, formal statement by Sudharsan Rajendiran)

/-! Finite Ramsey thinning for tables of Boolean values. -/

open scoped Classical

private theorem ramsey_hypergraph {α : Type*} [Fintype α] [Nonempty α] :
    ∀ k t : ℕ, ∃ M : ℕ, ∀ A : Finset ℕ, M ≤ A.card →
      ∀ c : Finset ℕ → α, ∃ B : Finset ℕ, B ⊆ A ∧ t ≤ B.card ∧
        ∃ col : α, ∀ T : Finset ℕ, T ⊆ B → T.card = k → c T = col := by
  intro k
  induction k with
  | zero =>
    intro t
    refine ⟨t, fun A hA c => ⟨A, Finset.Subset.rfl, hA, c ∅, ?_⟩⟩
    intro T _ hT
    rw [Finset.card_eq_zero.mp hT]
  | succ k ih_k =>
    have thin : ∀ m : ℕ, ∃ M : ℕ, ∀ A : Finset ℕ, M ≤ A.card →
        ∀ c : Finset ℕ → α, ∃ B : Finset ℕ, B ⊆ A ∧ m ≤ B.card ∧
          ∃ d : ℕ → α, ∀ x ∈ B, ∀ T : Finset ℕ, T ⊆ B → T.card = k →
            (∀ y ∈ T, x < y) → c (insert x T) = d x := by
      intro m
      induction m with
      | zero =>
        refine ⟨0, fun A _ _ => ⟨∅, Finset.empty_subset A, le_rfl,
          fun _ => Classical.arbitrary α, ?_⟩⟩
        intro x hx
        simp at hx
      | succ m ih_m =>
        obtain ⟨M₁, hM₁⟩ := ih_m
        obtain ⟨M₂, hM₂⟩ := ih_k M₁
        refine ⟨M₂ + 1, fun A hA c => ?_⟩
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        let x := A.min' hAne
        have hxA : x ∈ A := Finset.min'_mem A hAne
        have hA'card : M₂ ≤ (A.erase x).card := by
          rw [Finset.card_erase_of_mem hxA]
          omega
        obtain ⟨A₁, hA₁A', hA₁card, col, hcol⟩ :=
          hM₂ (A.erase x) hA'card (fun T => c (insert x T))
        obtain ⟨B₁, hB₁A₁, hB₁card, d₁, hd₁⟩ := hM₁ A₁ hA₁card c
        have hxB₁ : x ∉ B₁ := fun hx => (Finset.mem_erase.mp (hA₁A' (hB₁A₁ hx))).1 rfl
        have hlt : ∀ z ∈ B₁, x < z := by
          intro z hz
          have hz' : z ∈ A.erase x := hA₁A' (hB₁A₁ hz)
          have hzx : z ≠ x := (Finset.mem_erase.mp hz').1
          have hzA : z ∈ A := (Finset.mem_erase.mp hz').2
          exact lt_of_le_of_ne (Finset.min'_le A z hzA) hzx.symm
        refine ⟨insert x B₁, ?_, ?_, fun y => if y = x then col else d₁ y, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyB₁
          · exact hxA
          · exact (Finset.mem_erase.mp (hA₁A' (hB₁A₁ hyB₁))).2
        · rw [Finset.card_insert_of_notMem hxB₁]
          omega
        · intro y hy T hTB hTcard hgt
          rcases Finset.mem_insert.mp hy with rfl | hyB₁
          · simp only [↓reduceIte]
            have hTA₁ : T ⊆ A₁ := by
              intro z hz
              rcases Finset.mem_insert.mp (hTB hz) with rfl | hzB₁
              · exact False.elim ((lt_irrefl x) (hgt x hz))
              · exact hB₁A₁ hzB₁
            exact hcol T hTA₁ hTcard
          · have hyx : y ≠ x := fun h => hxB₁ (h ▸ hyB₁)
            simp only [hyx, ↓reduceIte]
            have hTB₁ : T ⊆ B₁ := by
              intro z hz
              rcases Finset.mem_insert.mp (hTB hz) with rfl | hzB₁
              · exact False.elim (lt_asymm (hlt y hyB₁) (hgt x hz))
              · exact hzB₁
            exact hd₁ y hyB₁ T hTB₁ hTcard hgt
    intro t
    obtain ⟨M, hM⟩ := thin (Fintype.card α * t)
    refine ⟨M, fun A hA c => ?_⟩
    obtain ⟨B₀, hB₀A, hB₀card, d, hd⟩ := hM A hA c
    obtain ⟨col, -, hcol_card⟩ :=
      Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (s := B₀) (t := (Finset.univ : Finset α)) (f := d) (n := t)
        (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
        (by simpa [Finset.card_univ] using hB₀card)
    let B := B₀.filter fun x => d x = col
    refine ⟨B, (Finset.filter_subset _ B₀).trans hB₀A, hcol_card, col, ?_⟩
    intro T hTB hTcard
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    let x := T.min' hTne
    have hxT : x ∈ T := Finset.min'_mem T hTne
    have hxB : x ∈ B := hTB hxT
    have hxB₀ : x ∈ B₀ := (Finset.mem_filter.mp hxB).1
    have hdx : d x = col := (Finset.mem_filter.mp hxB).2
    have hT'sub : T.erase x ⊆ B₀ :=
      (Finset.erase_subset x T).trans (hTB.trans (Finset.filter_subset _ B₀))
    have hT'card : (T.erase x).card = k := by
      rw [Finset.card_erase_of_mem hxT, hTcard]
      omega
    have hT'gt : ∀ y ∈ T.erase x, x < y := by
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
      exact lt_of_le_of_ne (Finset.min'_le T y hyT) hyx.symm
    have h_ins : insert x (T.erase x) = T := Finset.insert_erase hxT
    rw [← h_ins, hd x hxB₀ (T.erase x) hT'sub hT'card hT'gt, hdx]

private theorem ramsey_all_le {α : Type*} [Fintype α] [Nonempty α] :
    ∀ n t : ℕ, ∃ M : ℕ, ∀ A : Finset ℕ, M ≤ A.card →
      ∀ c : Finset ℕ → α, ∃ B : Finset ℕ, B ⊆ A ∧ t ≤ B.card ∧
        ∀ k ≤ n, ∃ col : α, ∀ T : Finset ℕ, T ⊆ B → T.card = k → c T = col := by
  intro n
  induction n with
  | zero =>
    intro t
    obtain ⟨M, hM⟩ := ramsey_hypergraph (α := α) 0 t
    refine ⟨M, fun A hA c => ?_⟩
    obtain ⟨B, hBA, hBcard, col, hcol⟩ := hM A hA c
    refine ⟨B, hBA, hBcard, fun k hk => ⟨col, ?_⟩⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact hcol
  | succ n ih =>
    intro t
    obtain ⟨M₁, hM₁⟩ := ramsey_hypergraph (α := α) (n + 1) t
    obtain ⟨M, hM⟩ := ih M₁
    refine ⟨M, fun A hA c => ?_⟩
    obtain ⟨B₁, hB₁A, hB₁card, hmono₁⟩ := hM A hA c
    obtain ⟨B, hBB₁, hBcard, col, hcol⟩ := hM₁ B₁ hB₁card c
    refine ⟨B, hBB₁.trans hB₁A, hBcard, fun k hk => ?_⟩
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨col', hcol'⟩ := hmono₁ k (Nat.lt_succ_iff.mp hlt)
      exact ⟨col', fun T hTB hTcard => hcol' T (hTB.trans hBB₁) hTcard⟩
    · exact ⟨col, hcol⟩

theorem OMA.solution : OMA.R_mo_401753_R1_H1_R2.H1 := by
  intro n b
  obtain ⟨M, hM⟩ := ramsey_all_le (α := Fin (n + 1) → Fin (n + 1) → Bool) n (n + b)
  refine ⟨M, fun A hA c => ?_⟩
  let c' : Finset ℕ → Fin (n + 1) → Fin (n + 1) → Bool :=
    fun T i j => decide (c T i.1 j.1)
  obtain ⟨B, hBA, hBcard, hmono⟩ := hM A hA c'
  refine ⟨B, hBA, hBcard, ?_⟩
  intro T hTB _ hTn i j hi hj hcT U hUB hUT
  obtain ⟨col, hcol⟩ := hmono T.card hTn
  have hT_eq : c' T = col := hcol T hTB rfl
  have hU_eq : c' U = col := hcol U hUB hUT
  have h_val : c' T ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ =
      c' U ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ := by
    rw [hT_eq, hU_eq]
  have h_true : decide (c U i j) = true := by
    exact h_val.symm.trans (decide_eq_true hcT)
  exact of_decide_eq_true h_true
