import OMAReductions.R_mo_408178_R1

-- Step mo-408178.R1.H2: hypothesis H2 of reduction mo-408178.R1
-- Credit: @ordinarybob
-- Transfinite back-and-forth of length omega_1, extending a countable elementary
-- correspondence by one element at each step: index steps by WithBot (aleph_1.ord.ToType), with bottom carrying (a, b);
-- build an elementary correspondence G : J -> N x N by well-founded recursion, and
-- extract an L-automorphism sigma : N ≃[L] N mapping a to b.

open FirstOrder Language Cardinal Function in
theorem OMA.solution : OMA.R_mo_408178_R1.H2 := by
  intro L N _ hcard hext a b hab
  classical
  let E {β : Type} (g : β → N × N) : Prop :=
    ∀ φ : L.Formula β, φ.Realize (Prod.fst ∘ g) ↔ φ.Realize (Prod.snd ∘ g)
  have key {β : Type} (g : β → N × N)
      (H : ∀ s : Finset β, ∃ γ, ∃ h : γ → N × N, E h ∧ ∀ i ∈ s, g i ∈ Set.range h) :
      E g := fun φ => by
    obtain ⟨γ, h, hE, hs⟩ := H φ.freeVarFinset
    choose f hf using fun x : φ.freeVarFinset => hs x.1 x.2
    have r (p : N × N → N) := BoundedFormula.realize_restrictFreeVar (f := f) (v := p ∘ h)
      (xs := default) (p ∘ g) fun x => congrArg p (hf x)
    exact (r _).symm.trans ((hE _).trans (r _))
  let α := (aleph.{0} 1).ord.ToType
  let J := WithBot α
  have : Nonempty N := ⟨a⟩
  obtain ⟨i⟩ : Nonempty (N ⊕ N ↪ α) := (le_def _ _).1
    (by simpa [α] using add_le_of_le (aleph0_le_aleph 1) hcard hcard)
  let e := invFun i
  let Q (x : α) (H : Set.Iio (x : J) → N × N) (p : N × N) : Prop :=
    (.inl p.1 = e x ∨ .inr p.2 = e x) ∧ E (Sum.elim H fun _ : Unit => p)
  let G : J → N × N := wellFounded_lt.fix <| WithBot.recBotCoe (fun _ => (a, b)) fun x H =>
    Classical.epsilon (Q x fun i => H i i.2)
  have hG (j) : G j = _ := wellFounded_lt.fix_eq _ j
  have hstep (x : α) (h : ∀ j < (x : J), E fun i : Set.Iic j => G i) : Q x (fun i => G i) (G x) := by
    have hlt : E fun i : Set.Iio (x : J) => G i := key _ fun s =>
      ⟨_, _, h _ ((Finset.sup_lt_iff (WithBot.bot_lt_coe x)).2 fun i _ => i.2),
        fun i hi => ⟨⟨i, Finset.le_sup (f := Subtype.val) hi⟩, rfl⟩⟩
    have : Countable (Set.Iio (x : J)) := by
      rw [WithBot.Iio_coe]
      exact (((le_aleph0_iff_set_countable.1 <| lt_aleph_one_iff.1 <| (mk_Iio_lt x (by simp [α])).trans_eq
        (by simp [α])).image _).union (Set.countable_singleton _)).to_subtype
    rw [hG x]
    apply Classical.epsilon_spec
    rcases hx : e x with y | y
    · obtain ⟨d, hd⟩ := hext _ _ _ hlt y
      exact ⟨(y, d), .inl hx.symm, fun φ => by simp only [Sum.comp_elim]; exact hd φ⟩
    · obtain ⟨d, hd⟩ := hext _ _ _ (fun φ => (hlt φ).symm) y
      exact ⟨(d, y), .inr hx.symm, fun φ => by simp only [Sum.comp_elim]; exact (hd φ).symm⟩
  have hP (j : J) : E fun i : Set.Iic j => G i := wellFounded_lt.induction j <| WithBot.recBotCoe
    (fun _ => key _ fun _ => ⟨Unit, fun _ => (a, b), hab, fun i _ =>
      ⟨(), (hG ⊥).symm.trans (congrArg G (bot_unique i.2).symm)⟩⟩)
    fun x ih => key _ fun _ => ⟨_, _, (hstep x ih).2, fun i _ => (Set.mem_Iic.1 i.2).lt_or_eq.elim
      (fun h => ⟨.inl ⟨_, h⟩, rfl⟩) fun h => ⟨.inr (), congrArg G h.symm⟩⟩
  have hall : E G := key _ fun s => ⟨_, _, hP (s.sup id), fun i hi => ⟨⟨i, Finset.le_sup (f := id) hi⟩, rfl⟩⟩
  have he : e.Surjective := invFun_surjective i.injective
  have hf : Surjective fun j => (G j).1 := fun y => by
    obtain ⟨x, hx⟩ := he (.inl y)
    exact ⟨x, by simpa [hx] using (hstep x fun j _ => hP j).1⟩
  let σ : N ↪ₑ[L] N := ⟨fun y => (G (surjInv hf y)).2, fun n φ y => by
    simpa [comp_def, surjInv_eq hf] using
      (hall (φ.relabel (surjInv hf ∘ y))).symm⟩
  have hσ (j) : σ (G j).1 = (G j).2 := Formula.realize_equal.1
    ((hall ((Term.var (surjInv hf (G j).1)).equal (Term.var j))).1
      (Formula.realize_equal.2 (surjInv_eq hf _)))
  refine ⟨⟨.ofBijective σ ⟨σ.injective, fun y => ?_⟩, σ.map_fun, σ.map_rel⟩, ?_⟩
  · obtain ⟨x, hx⟩ := he (.inr y)
    exact ⟨(G x).1, (hσ x).trans (by simpa [hx] using (hstep x fun j _ => hP j).1)⟩
  · have := hσ ⊥
    rwa [hG ⊥] at this
