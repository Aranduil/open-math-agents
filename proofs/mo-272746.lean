import OMAStatements.S_mo_272746
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_272746.main := by
  open OMA.S_mo_272746 in
  have a (H : NoIntermSurjCH) : RathjenCH := fun A hA =>
    have := nonempty_subtype.2 hA
    (finite_or_infinite {x // A x}).elim (fun _ => .inl (exists_surjective_nat _))
      fun _ => H A ⟨_, (Infinite.natEmbedding _).injective⟩
  have b (H : EquivCH) : RathjenCH := a fun A h =>
    (H A h).imp (fun ⟨e⟩ => ⟨_, e.symm.surjective⟩) fun ⟨e⟩ => ⟨_, e.surjective⟩
  have c (P : PartitionPrincipleCantor) (R : RathjenCH) : CardCH_Inj := fun A ⟨f, _⟩ =>
    (R A ⟨_, (f 0).2⟩).imp (P A).1 (P A).2
  have d : ¬ Surj Nat Cantor := fun ⟨f, h⟩ =>
    let ⟨n, e⟩ := h fun m => !f m m
    by simpa using congrFun e n
  refine ⟨⟨⟨fun n m => m == n, fun x y h => by simpa using congrFun h x⟩, d,
      fun ⟨e⟩ => d ⟨_, e.symm.surjective⟩, Cardinal.eq.1 (by simp)⟩,
    ⟨a, b⟩, ⟨c, fun P R ⟨A, h1, h2, h3⟩ => (c P R A h1).elim h2 h3,
      fun P C => ⟨fun R A h => (c P R A h).imp ((C A).1 h) (C A).2, b⟩⟩, ?_, ?_⟩
  · let F : Z4Hom z4Nat z4Triv := ⟨fun n => ⟨.inl (.inl n), trivial⟩, fun _ _ => rfl⟩
    have s : Function.Surjective F.toFun := by
      rintro ⟨(n | _) | _, h⟩
      exacts [⟨n, rfl⟩, h.elim, h.elim]
    refine ⟨⟨F, fun _ _ h => by cases h; rfl⟩, ⟨⟨_, fun g x => ?_⟩, Function.injective_surjInv s⟩, F, s⟩
    obtain ⟨n, rfl⟩ := s x
    rfl
  · refine ⟨⟨⟨fun n => ⟨.inl (.inl n), trivial⟩, fun _ _ => rfl⟩, fun _ _ h => by cases h; rfl⟩,
      fun ⟨f, hf⟩ => (nomatch congrArg Subtype.val (hf (f.map_act 1 ⟨.inr (0, 0), trivial⟩))),
      ?_, fun ⟨f, hf⟩ => ?_⟩
    · let F : z4Space.carrier → z4Space.carrier := fun
        | .inr (0, k) => .inl (.inr (Fin.ofNat 2 k))
        | .inr (n + 1, k) => .inr (n, k)
        | x => x
      refine ⟨⟨fun x => F x.1, fun g ⟨x, _⟩ => ?_⟩, ?_⟩
      · rcases x with (_ | _) | ⟨_ | n, k⟩
        any_goals rfl
        fin_cases g <;> fin_cases k <;> rfl
      · rintro ((n | b) | ⟨n, k⟩)
        exacts [⟨⟨.inl (.inl n), trivial⟩, rfl⟩,
          ⟨⟨.inr (0, b.castAdd 2), trivial⟩, by fin_cases b <;> rfl⟩,
          ⟨⟨.inr (n + 1, k), trivial⟩, rfl⟩]
    · have key : ∀ y, z4Interm.act 2 y = y → z4Interm.act 1 y = y := by
        rintro ⟨(_ | _) | ⟨n, k⟩, h⟩ e
        exacts [rfl, h.elim, by fin_cases k <;> cases e]
      exact nomatch hf ((f.map_act 1 (.inl (.inr 0))).trans (key _ (f.map_act 2 _).symm))
