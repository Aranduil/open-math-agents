import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

-- Step VaughtConjecture.vaught_conjecture.R1.H2.R1.H3: hypothesis H3 of reduction VaughtConjecture.vaught_conjecture.R1.H2.R1
-- Credit: @MatEE404
-- H3 := ∀ {L : FirstOrder.Language.{0,0}} (T : L.Theory), T.IsComplete → ∀ M N : T.ModelType.{0,0,0}, Countable M → Countable N → Atomic M → Atomic N → Nonempty (M ≃[L] N)

section
open FirstOrder FirstOrder.Language

/-- Forth step: a type-preserving pair of tuples extends by any element on the atomic side. -/
lemma VaughtAtomicUnique.extend {L : FirstOrder.Language.{0,0}} {T : L.Theory} {M N : T.ModelType.{0,0,0}} {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h : ∀ ψ : L.Formula (Fin n), ψ.Realize a ↔ ψ.Realize b) (m : M)
    (hM : ∃ φ : L[[Fin (n+1)]].Sentence, φ ∈ T.typeOf (Fin.snoc a m : _ → M) ∧
      ∀ q : T.CompleteType (Fin (n+1)), φ ∈ q → q = T.typeOf (Fin.snoc a m : _ → M)) :
    ∃ y : N, ∀ ψ : L.Formula (Fin (n+1)),
      ψ.Realize (Fin.snoc a m : _ → M) ↔ ψ.Realize (Fin.snoc b y : _ → N) := by
  obtain ⟨φ, hφ, hiso⟩ := hM
  obtain ⟨χ, rfl⟩ := Formula.equivSentence.surjective φ
  have := h ((χ.relabel (Fin.snoc Sum.inl (Sum.inr ()))).iExs Unit)
  simp only [Formula.realize_iExs, Formula.realize_relabel, Fin.comp_snoc, Sum.elim_comp_inl,
    Sum.elim_inr] at this
  obtain ⟨i, hi⟩ := this.1 ⟨fun _ => m, Theory.CompleteType.formula_mem_typeOf.1 hφ⟩
  refine ⟨i (), fun ψ => ?_⟩
  simp only [← Theory.CompleteType.formula_mem_typeOf (T := T),
    hiso _ (Theory.CompleteType.formula_mem_typeOf.2 hi)]

theorem OMA.solution : OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1.H3 := by
  intro L T hT M N _ _ hMa hNa
  let E k (z : Fin k → M × N) : Prop := ∀ ψ : L.Formula (Fin k),
    ψ.Realize (Prod.fst ∘ z) ↔ ψ.Realize (Prod.snd ∘ z)
  have base : E 0 Fin.elim0 := fun ψ => by
    have := (hT.realize_sentence_iff (ψ.relabel Fin.elim0) M).trans
      (hT.realize_sentence_iff (ψ.relabel Fin.elim0) N).symm
    simp only [Sentence.Realize, Formula.realize_relabel] at this
    convert this using 2
  have step (r : M ⊕ N) k z (h : E k z) :
      ∃ p, E (k+1) (Fin.snoc z p) ∧ r.elim (· = p.1) (· = p.2) := by
    simp only [E, Fin.comp_snoc]
    rcases r with m | n
    · obtain ⟨y, hy⟩ := VaughtAtomicUnique.extend h m (hMa _ _)
      exact ⟨(m, y), hy, rfl⟩
    · obtain ⟨x, hx⟩ := VaughtAtomicUnique.extend (fun ψ => (h ψ).symm) n (hNa _ _)
      exact ⟨(x, n), fun ψ => (hx ψ).symm, rfl⟩
  obtain ⟨r, hr⟩ := exists_surjective_nat (M ⊕ N)
  choose f hf using step
  let S : ∀ k, {z // E k z} := fun k => Nat.rec ⟨Fin.elim0, base⟩
    (fun k z => ⟨Fin.snoc z.1 (f (r k) k z.1 z.2), (hf _ _ _ _).1⟩) k
  let w k := f (r k) k (S k).1 (S k).2
  have coh k : (S k).1 = fun i : Fin k => w i := by
    induction k with
    | zero => exact Subsingleton.elim _ _
    | succ k ih =>
      change (Fin.snoc (S k).1 (w k) : _ → M × N) = _
      rw [ih]
      exact Fin.snoc_init_self fun i : Fin (k+1) => w i
  have key n (g : Fin n → ℕ) (ψ : L.Formula (Fin n)) :
      ψ.Realize (fun t => (w (g t)).1) ↔ ψ.Realize (fun t => (w (g t)).2) := by
    obtain ⟨K, hK⟩ := Finite.exists_le g
    have h := (S (K+1)).2
    rw [coh] at h
    simpa [Formula.realize_relabel, Function.comp_def] using
      h (ψ.relabel fun t => ⟨g t, Nat.lt_succ_of_le (hK t)⟩)
  have hw k : (r k).elim (· = (w k).1) (· = (w k).2) := (hf _ _ _ _).2
  have hx (m : M) : ∃ i, (w i).1 = m := by
    obtain ⟨k, hk⟩ := hr (.inl m)
    have := hw k
    rw [hk] at this
    exact ⟨k, this ▸ rfl⟩
  have hy (n : N) : ∃ i, (w i).2 = n := by
    obtain ⟨k, hk⟩ := hr (.inr n)
    have := hw k
    rw [hk] at this
    exact ⟨k, this ▸ rfl⟩
  choose idx hidx using hx
  let F : M ↪ₑ[L] N := ⟨fun m => (w (idx m)).2, fun n ψ v => by
    simpa [Function.comp_def, hidx] using (key n (idx ∘ v) ψ).symm⟩
  refine ⟨⟨.ofBijective F ⟨F.injective, fun b => ?_⟩, F.map_fun, F.map_rel⟩⟩
  obtain ⟨i, rfl⟩ := hy b
  have := (key 2 ![idx (w i).1, i] ((Term.var 0).equal (Term.var 1))).1 (by simp [hidx])
  simp at this
  exact ⟨(w i).1, this⟩

end
