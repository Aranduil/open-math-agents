import OMAStatements.S_mo_481612
import Mathlib

-- Source: https://mathoverflow.net/questions/481612
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/767afb02de7714a93b1f35be8d0a614004646331/proofs/mo-481612.lean
-- Background: https://www.math.toronto.edu/sunger/ucla/LogicSummerSchool/ForcingNotes.pdf#page=18

open OMA.S_mo_481612

/-- Count the antichain using its equivalent range of witnesses. -/
private theorem transfer {X Y : Type} {A : Set X} (f : A → Y) (hf : Function.Injective f)
    (hc : (Set.range f).Countable) : A.Countable :=
  Set.countable_coe_iff.mp ((Equiv.ofInjective f hf).countable_iff.mpr hc.to_subtype)

theorem OMA.solution : type_of% @OMA.S_mo_481612.main := by
  classical
  intro T _ h hm pred tree levels chains
  constructor
  · rintro ⟨P, inst, ne, cc, R, mono, down, chain, dense⟩
    obtain ⟨q,t,_,_,ht⟩ := dense ne.some (⟨0, Ordinal.omega_pos 1⟩ : Level)
    refine ⟨{x | ∃ r, R r x}, ⟨t,q,ht⟩, ?_, ?_, ?_⟩
    · rintro x ⟨r,hr⟩ y hy
      exact ⟨r, down r x y hy hr⟩
    · rintro x ⟨r,hr⟩ a ha
      obtain ⟨s,y,hs,hy,hy'⟩ := dense r a
      refine ⟨y, ⟨s,hy'⟩, ?_,hy⟩
      rcases chain s x y (mono r s x hs hr) hy' with e|e
      · exact e
      · by_contra hn
        exact absurd (hm (lt_of_le_not_ge e hn)) (by simpa [hy] using ha)
    · intro A sub anti
      choose f hf using fun x : A => sub x.property
      have bad : ∀ x y : A, x ≠ y → ¬ ∃ r, r ≤ f x ∧ r ≤ f y := by
        rintro x y hn ⟨r,hx,hy⟩
        exact anti x.property y.property (hn ∘ Subtype.ext)
          (chain r _ _ (mono _ _ _ hx (hf x)) (mono _ _ _ hy (hf y)))
      refine transfer f ?_ (cc _ (Pairwise.range_pairwise (by intro x y; exact bad x y)))
      intro x y e
      by_contra hn
      exact bad x y hn ⟨f x,le_rfl,e.le⟩
  · rintro ⟨S,ne,down,extn,anti⟩
    let P := OrderDual S
    -- Stronger conditions are higher nodes. Each asserts its own initial segment.
    refine ⟨P, inferInstance, ⟨⟨ne.choose,ne.choose_spec⟩⟩, ?_, (fun p t => t ≤ (p : S).val),
      fun _ _ _ hp ht => ht.trans hp, fun _ _ _ hu ht => hu.trans ht,
      fun _ _ _ ht hu => tree _ _ _ ht hu, ?_⟩
    · intro A hA
      let f (x : A) : T := (x.val : S).val
      apply transfer f (fun _ _ e => Subtype.ext (Subtype.ext e))
      apply anti
      · rintro _ ⟨x,rfl⟩
        exact (x.val : S).property
      · apply Pairwise.range_pairwise
        intro x y hn hxy
        apply hA x.property y.property (hn ∘ Subtype.ext)
        rcases hxy with e | e
        · exact ⟨y.val,e,le_rfl⟩
        · exact ⟨x.val,le_rfl,e⟩
    · intro p a
      rcases le_total (h (p : S).val) a with ha|ha
      · obtain ⟨u,hu,hle,he⟩ := extn _ (p : S).property a ha
        exact ⟨⟨u,hu⟩,u,hle,he,le_rfl⟩
      · obtain ⟨u,⟨hu,he⟩,_⟩ := pred (p : S).val a ha
        exact ⟨p,u,le_rfl,he,hu⟩
