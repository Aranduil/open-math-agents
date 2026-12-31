import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2_H2_R1.H3 := by
  classical
  intro N m p E hp cover gap
  let R (k : ℕ) (x y : Fin N) := ∃ f : ℕ → Fin N × Fin N, f k = (x, y) ∧
    (∀ i ≤ k, E (2*i) (f i).1 (f i).2) ∧ (∀ i < k, (f i).2 = (f (i+1)).1 ∨ (f i).1 = (f (i+1)).2)
  let B (i : ℕ) (x y : Fin N) := ∃ f : ℕ → Fin N × Fin N, f i = (x, y) ∧
    (∀ j, i ≤ j → j ≤ m → E (2*j) (f j).1 (f j).2) ∧
    (∀ j, i ≤ j → j < m → (f j).2 = (f (j+1)).1 ∨ (f j).1 = (f (j+1)).2)
  let Th (x y : Fin N) := ∃ f : ℕ → Fin N × Fin N, f p = (x, y) ∧
    (∀ i ≤ m, E (2*i) (f i).1 (f i).2) ∧ (∀ i < m, (f i).2 = (f (i+1)).1 ∨ (f i).1 = (f (i+1)).2)
  have hR0 {x y} (h : E 0 x y) : R 0 x y :=
    ⟨fun _ => (x, y), rfl, fun i hi => (by obtain rfl : i = 0 := (by omega); exact h), fun i hi => by omega⟩
  have hRs {i a b x y} (q : R i a b) (h : E (2*(i+1)) x y) (l : b = x ∨ a = y) : R (i+1) x y := by
    obtain ⟨f, eq, ed, st⟩ := q
    refine ⟨fun j => if j ≤ i then f j else (x, y), if_neg (by omega), fun j hj => ?_, fun j hj => ?_⟩
    · dsimp only; split_ifs
      · exact ed j ‹_›
      · obtain rfl : j = i+1 := (by omega); exact h
    · dsimp only; split_ifs
      · exact st j (by omega)
      · obtain rfl : j = i := (by omega); rwa [eq]
      · omega
      · omega
  have hBm {x y} (h : E (2*m) x y) : B m x y :=
    ⟨fun _ => (x, y), rfl, fun j h1 h2 => (by obtain rfl : j = m := (by omega); exact h), fun j h1 h2 => by omega⟩
  have hBs {i a b x y} (q : B (i+1) x y) (h : E (2*i) a b) (l : b = x ∨ a = y) : B i a b := by
    obtain ⟨f, eq, ed, st⟩ := q
    refine ⟨fun j => if j = i then (a, b) else f j, if_pos rfl, fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
    · dsimp only; split_ifs with c
      · subst c; exact h
      · exact ed j (by omega) h2
    · dsimp only; split_ifs with c1 c2
      · omega
      · subst c1; rwa [eq]
      · omega
      · exact st j (by omega) h2
  have hGl {x y} (a : R p x y) (b : B p x y) : Th x y := by
    obtain ⟨f, hf, ef, sf⟩ := a; obtain ⟨g, hg, eg, sg⟩ := b
    refine ⟨fun j => if j < p then f j else g j, by simp [hg], fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only; split_ifs
      · exact ef i (by omega)
      · exact eg i (by omega) hi
    · dsimp only; split_ifs
      · exact sf i (by omega)
      · obtain rfl : i + 1 = p := (by omega); simpa [hf, hg] using sf i (by omega)
      · omega
      · exact sg i (by omega) hi
  let bin (i : ℕ) (x y : Fin N) :=
    (E (2*i) x y ∧ if i < p then R i x y else ¬B i x y) ∨ E (2*i+1) x y ∨
    (E (2*(i+1)) x y ∧ if i < p then ¬R (i+1) x y else B (i+1) x y)
  have sep {i x y z} (h : bin i x y) (g : bin i y z) : False := by
    rcases h with ⟨a, u⟩ | a | ⟨a, u⟩ <;> rcases g with ⟨b, v⟩ | b | ⟨b, v⟩ <;>
      try exact absurd (gap _ _ _ _ _ a b) (by omega)
    · split_ifs at u v with hi
      · exact v (hRs u b (.inl rfl))
      · exact u (hBs v a (.inl rfl))
    · split_ifs at u v with hi
      · exact u (hRs v a (.inr rfl))
      · exact v (hBs u b (.inr rfl))
  have place {k x y} (hk : k ≤ 2*m) (h : E k x y) : Th x y ∨ ∃ i : Fin m, bin i.val x y := by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
    · have low (hj : 0 < j) (u : if j ≤ p then ¬R j x y else B j x y) : ∃ i : Fin m, bin i.val x y := by
        refine ⟨⟨j-1, by omega⟩, .inr (.inr ⟨by simpa [Nat.sub_add_cancel hj] using h, ?_⟩)⟩
        dsimp only; split_ifs at u ⊢ <;> first | exact u | (simpa [Nat.sub_add_cancel hj] using u) | omega
      rcases lt_trichotomy j p with lt | rfl | gt
      · by_cases a : R j x y
        · exact .inr ⟨⟨j, by omega⟩, .inl ⟨h, by simpa [lt] using a⟩⟩
        · exact .inr (low (by by_contra h0; obtain rfl : j = 0 := (by omega); exact a (hR0 h))
            (by simpa [lt.le] using a))
      · by_cases a : R j x y
        · by_cases b : B j x y
          · exact .inl (hGl a b)
          · exact .inr ⟨⟨j, by by_contra h0; obtain rfl : j = m := (by omega); exact b (hBm h)⟩,
              .inl ⟨h, by simp [b]⟩⟩
        · exact .inr (low (by by_contra h0; obtain rfl : j = 0 := (by omega); exact a (hR0 h))
            (by simp [a]))
      · by_cases b : B j x y
        · exact .inr (low (by omega) (by rw [if_neg (by omega)]; exact b))
        · exact .inr ⟨⟨j, by by_contra h0; obtain rfl : j = m := (by omega); exact b (hBm h)⟩,
            .inl ⟨h, by dsimp only; rw [if_neg (by omega)]; exact b⟩⟩
    · exact .inr ⟨⟨j, by omega⟩, .inr (.inl h)⟩
  let code (x : Fin N) (i : Fin m) := decide (∃ z, bin i.val x z)
  have coll {x y} (ne : x ≠ y) (eq : code x = code y) : Th x y ∨ Th y x := by
    have step {a b k} (hk : k ≤ 2*m) (h : E k a b) (e : code a = code b) : Th a b :=
      (place hk h).elim id fun ⟨i, hi⟩ =>
        let ⟨z, hz⟩ := of_decide_eq_true (e ▸ decide_eq_true ⟨b, hi⟩ : code b i = true)
        (sep hi hz).elim
    obtain ⟨k, hk, h | h⟩ := cover x y ne
    · exact .inl (step hk h eq)
    · exact .inr (step hk h eq.symm)
  let T := Finset.univ.filter fun x => ∃ y, code x = code y ∧ Th x y
  have no {x y} (h : Th x y) : y ∉ T := by
    rintro hy
    obtain ⟨z, _, g, hg, eg, _⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨f, hf, ef, _⟩ := h
    have a := ef p hp; rw [hf] at a; have b := eg p hp; rw [hg] at b
    exact absurd (gap _ _ _ _ _ a b) (by omega)
  let f (x : Fin N) := if hx : x ∈ T then ((Finset.mem_filter.mp hx).2).choose else x
  have hf {x} (hx : x ∈ T) : code x = code (f x) ∧ Th x (f x) := by
    simpa only [f, dif_pos hx] using ((Finset.mem_filter.mp hx).2).choose_spec
  refine ⟨T, f, ?_, ?_, fun x hx => ⟨no (hf hx).2, (hf hx).2⟩⟩
  · have inj : Function.Injective (fun x : ↥(Tᶜ : Finset (Fin N)) => code x.1) := by
      intro x y he; apply Subtype.ext; by_contra ne
      rcases coll ne he with e | e
      · exact Finset.mem_compl.mp x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he, e⟩)
      · exact Finset.mem_compl.mp y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, he.symm, e⟩)
    have b := Fintype.card_le_of_injective _ inj
    simp at b; omega
  · intro x hx y hy he; by_contra ne
    rcases coll ne ((hf hx).1.trans ((congrArg code he).trans (hf hy).1.symm)) with e | e
    · exact no e hy
    · exact no e hx
