import OMAStatements.S_unambiguous_cfg_equivalence

-- Reduction unambiguous-cfg-equivalence.R1 of Is equivalence of unambiguous context-free grammars decidable?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_unambiguous_cfg_equivalence_R1

open OMA.S_unambiguous_cfg_equivalence
open scoped Classical

/- A position test asks whether the letter at a specified index is a specified
   value. The value none covers indices beyond the end of the word.

   The first question is about counts. Compare the numbers of words of each
   length accepted by a finite automaton and satisfying a list of position
   tests. Seek a computable cutoff for these profiles at fixed state and test
   budgets. One possible route is to mark the tested letters in order and
   use a separate commuting length variable for each intervening gap.
   All choices of the positions are tested below the cutoff. -/
def H1 : Prop :=
  ∃ b : (EncCFG × EncCFG) × ℕ → ℕ, Computable b ∧
    ∀ (G H : EncCFG) (k : ℕ),
      IsUnambiguous (toGrammar G) → IsUnambiguous (toGrammar H) →
      let P := fun n : ℕ => ∀ (U V : Finset (List ℕ)),
        (∀ w, w ∈ U ↔ w.length = n ∧ w ∈ (toGrammar G).language) →
        (∀ w, w ∈ V ↔ w.length = n ∧ w ∈ (toGrammar H).language) →
        ∀ (M : DFA ℕ (Fin k)) (t : List (List ℕ → Prop)),
          (∀ p ∈ t, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a) →
          t.length ≤ k + k →
          (U.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).card =
          (V.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).card
      (∀ n ≤ b ((G,H),k), P n) → ∀ n, P n

/- The second question concerns one finite length slice. Suppose every
   automaton with the specified number of states sees equal counts.
   Can we restrict a nonempty symmetric difference by one automaton and
   at most k position tests so the surviving words fail to realize all
   Boolean patterns on any set of more than k position tests?

   For example, if the surviving words have the form a^i b^(n-i),
   the truth of each test is constant or changes at one threshold in i.
   Two such tests together realize at most three patterns, even for an
   arbitrarily large set of surviving words. The general claim is open
   here. The width is exponential in the number of rules and RHS symbols. -/
def H2 : Prop :=
  ∀ (G H : EncCFG) (n : ℕ),
    IsUnambiguous (toGrammar G) → IsUnambiguous (toGrammar H) →
    let k := 2 ^ (G.2.length + H.2.length +
      (G.2.flatMap Prod.snd).length + (H.2.flatMap Prod.snd).length + 1)
    ∀ (U V : Finset (List ℕ)),
      (∀ w, w ∈ U ↔ w.length = n ∧ w ∈ (toGrammar G).language) →
      (∀ w, w ∈ V ↔ w.length = n ∧ w ∈ (toGrammar H).language) →
      (∀ M : DFA ℕ (Fin k), (U.filter fun w => w ∈ M.accepts).card =
        (V.filter fun w => w ∈ M.accepts).card) →
      U ≠ V →
      ∃ (M : DFA ℕ (Fin k)) (t : List (List ℕ → Prop)),
        (∀ p ∈ t, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a) ∧
        t.length ≤ k ∧
        let C := ((U \ V) ∪ (V \ U)).filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w
        C.Nonempty ∧ ¬ ∃ I : Finset (List ℕ → Prop),
          (∀ p ∈ I, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a) ∧
          k < I.card ∧ ∀ J ⊆ I, ∃ w ∈ C, ∀ p ∈ I, (p w ↔ p ∈ J)

/- Choose a smallest family of tests with unequal counts for an all-true
   outcome. Every proper subfamily has equal counts. Flipping a test in
   the full family then negates the discrepancy, so each outcome occurs.
   This conclusion concerns projections. Other letters may vary freely. -/
theorem projected {α : Type} [DecidableEq α] {X : (α → Prop) → Prop}
    (sep : ∀ x y : α, x ≠ y → ∃ P, X P ∧ P x ∧ ¬ P y)
    {k : ℕ} {A B : Finset α} (dis : Disjoint A B) (ne : A.Nonempty)
    (bal : ∀ t : List (α → Prop), (∀ p ∈ t, X p) → t.length ≤ k →
      (A.filter fun w => ∀ p ∈ t, p w).card =
      (B.filter fun w => ∀ p ∈ t, p w).card) :
    ∃ I : Finset (α → Prop), (∀ p ∈ I, X p) ∧ k < I.card ∧
      ∀ J ⊆ I, ∃ w ∈ A ∪ B, ∀ p ∈ I, (p w ↔ p ∈ J) := by
  let C := fun (Z : Finset α) (R D : Finset (α → Prop)) =>
    (Z.filter fun w => (∀ p ∈ R, p w) ∧ ∀ p ∈ D, ¬ p w).card
  let Bad := fun (n : ℕ) => ∃ R : Finset (α → Prop), (∀ p ∈ R, X p) ∧
    R.card = n ∧ C A R ∅ ≠ C B R ∅
  have exists_bad : ∃ n, Bad n := by
    obtain ⟨x,hx⟩ := ne
    have local_sep : ∀ y : B, ∃ P, X P ∧ P x ∧ ¬ P y.val := by
      intro y
      exact sep x y.val (fun e => Finset.disjoint_left.mp dis hx (e.symm ▸ y.property))
    choose g hg using local_sep
    let R := Finset.univ.image g
    refine ⟨R.card, R, ?_, rfl, ?_⟩
    · intro p hp
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
      exact (hg y).1
    have pos : 0 < C A R ∅ := by
      refine Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_, by simp⟩⟩
      intro p hp
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
      exact (hg y).2.1
    have neg : C B R ∅ = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,hh,_⟩ := Finset.mem_filter.mp hy
      exact (hg ⟨y,hy⟩).2.2 (hh _ (Finset.mem_image.mpr ⟨⟨y,hy⟩,Finset.mem_univ _,rfl⟩))
    omega
  obtain ⟨I,hI,hc,hd⟩ := Nat.find_spec exists_bad
  have bound : k < I.card := by
    by_contra! h
    apply hd
    simpa [C] using bal I.toList (by simpa using hI) (by simpa)
  have minimal : ∀ R : Finset (α → Prop), R ⊆ I →
      (C A R ∅ ≠ C B R ∅ ↔ R = I) := by
    intro R hR
    refine ⟨?_,fun he => he.symm ▸ hd⟩
    intro h
    have hh := Nat.find_min' exists_bad (m := R.card) ⟨R,fun p hp => hI p (hR hp),rfl,h⟩
    exact Finset.eq_of_subset_of_card_le hR (hc.symm ▸ hh)
  have split : ∀ (Z : Finset α) (R D : Finset (α → Prop)) (p : α → Prop),
      C Z R (insert p D) + C Z (insert p R) D = C Z R D := by
    intro Z R D p
    let F := Z.filter fun w => (∀ q ∈ R, q w) ∧ ∀ q ∈ D, ¬ q w
    have h₁ : C Z R (insert p D) = (F.filter fun w => ¬ p w).card := by
      apply congrArg Finset.card
      ext w
      simp [F]
      tauto
    have h₂ : C Z (insert p R) D = (F.filter p).card := by
      apply congrArg Finset.card
      ext w
      simp [F]
      tauto
    rw [h₁,h₂,add_comm]
    exact Finset.card_filter_add_card_filter_not (s := F) p
  have mixed : ∀ (D R : Finset (α → Prop)), D ∪ R ⊆ I → Disjoint D R →
      (C A R D ≠ C B R D ↔ D ∪ R = I) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro R hR _
      rw [Finset.empty_union] at hR ⊢
      exact minimal R hR
    | @insert p D hp ih =>
      intro R hsub hdis
      have hpR : p ∉ R := (Finset.disjoint_insert_left.mp hdis).1
      have dr := (Finset.disjoint_insert_left.mp hdis).2
      have hep : D ∪ insert p R = insert p D ∪ R := by ext; simp
      have h₀ : D ∪ R ⊆ I := by
        intro y hy
        apply hsub
        simp only [Finset.mem_union, Finset.mem_insert] at hy ⊢
        tauto
      have hne : D ∪ R ≠ I := by
        intro he
        have hpI : p ∈ I := hsub (by simp)
        rw [← he] at hpI
        simp [hp,hpR] at hpI
      have hz := not_ne_iff.mp (mt (ih R h₀ dr).mp hne)
      have hx := ih (insert p R) (hep.symm ▸ hsub)
        (Finset.disjoint_insert_right.mpr ⟨hp,dr⟩)
      rw [hep] at hx
      rw [← hx]
      have hA := split A R D p
      have hB := split B R D p
      omega
  refine ⟨I,hI,bound,?_⟩
  intro J hJ
  have hh := (mixed (I \ J) J (Finset.sdiff_union_of_subset hJ).le
    Finset.sdiff_disjoint).mpr (Finset.sdiff_union_of_subset hJ)
  have ex : 0 < C A J (I \ J) ∨ 0 < C B J (I \ J) := by omega
  have getw : ∀ Z ⊆ A ∪ B, 0 < C Z J (I \ J) →
      ∃ w ∈ A ∪ B, ∀ p ∈ I, (p w ↔ p ∈ J) := by
    intro Z hZ hpos
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨hw,hyes,hno⟩ := Finset.mem_filter.mp hw
    refine ⟨w,hZ hw,?_⟩
    intro p hp
    exact ⟨fun h => Classical.byContradiction fun hn => hno p (Finset.mem_sdiff.mpr ⟨hp,hn⟩) h, hyes p⟩
  exact ex.elim (getw A Finset.subset_union_left) (getw B Finset.subset_union_right)

/- Cancel the common words in a restricted cell. A further k tests can
   still be appended to its defining tests within the original budget. -/
theorem filtered_patterns {k : ℕ} {U V : Finset (List ℕ)} {M : DFA ℕ (Fin k)}
    (h : ∀ t : List (List ℕ → Prop),
      (∀ p ∈ t, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a) →
      t.length ≤ k + k →
      (U.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).card =
      (V.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).card)
    (t : List (List ℕ → Prop))
    (ht : ∀ p ∈ t, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a)
    (hl : t.length ≤ k) :
    let C := ((U \ V) ∪ (V \ U)).filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w
    C.Nonempty → ∃ I : Finset (List ℕ → Prop),
          (∀ p ∈ I, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a) ∧
          k < I.card ∧ ∀ J ⊆ I, ∃ w ∈ C, ∀ p ∈ I, (p w ↔ p ∈ J) := by
  let X : (List ℕ → Prop) → Prop := fun p =>
    ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a
  have sep : ∀ x y : List ℕ, x ≠ y → ∃ P, X P ∧ P x ∧ ¬ P y := by
    intro x y he
    obtain ⟨i,hi⟩ : ∃ i : ℕ, x[i]? ≠ y[i]? := by
      by_contra! heq
      exact he (List.ext_getElem? heq)
    exact ⟨fun z => z[i]? = x[i]?, ⟨i,x[i]?,rfl⟩, rfl, Ne.symm hi⟩
  let F := fun w : List ℕ => w ∈ M.accepts ∧ ∀ p ∈ t, p w
  let A := (U \ V).filter F
  let B := (V \ U).filter F
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw').1).1
  have eq : ((U \ V) ∪ (V \ U)).filter F = A ∪ B := by
    ext w
    simp [A,B, or_and_right]
  have hb : ∀ s : List (List ℕ → Prop), (∀ p ∈ s, X p) → s.length ≤ k →
      (A.filter fun w => ∀ p ∈ s, p w).card = (B.filter fun w => ∀ p ∈ s, p w).card := by
    intro s hs hl'
    have he := h (t ++ s) (by
      intro p hp
      exact (List.mem_append.mp hp).elim (ht p) (hs p))
      (by simpa using Nat.add_le_add hl hl')
    let D := fun w : List ℕ => w ∈ M.accepts ∧ ∀ p ∈ t ++ s, p w
    have aux : ∀ L R : Finset (List ℕ),
        (((L \ R).filter F).filter fun w => ∀ p ∈ s, p w) =
        (L.filter D \ R.filter D) := by
      intro L R
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, D, F, List.forall_mem_append]
      tauto
    dsimp only [A,B]
    rw [aux,aux,Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm]
    exact congrArg (fun u => u - _) he
  have same : A.card = B.card := by simpa using hb [] (by simp) (by simp)
  change (((U \ V) ∪ (V \ U)).filter F).Nonempty → _
  rw [eq]
  intro hne
  have hpos := Finset.card_pos.mpr hne
  rw [Finset.card_union_of_disjoint hd] at hpos
  exact projected sep hd (Finset.card_pos.mp (by omega : 0 < A.card)) hb

open Primrec

-- Every terminal appearing in a derivation comes from a rule.
theorem alphabet_support (G : EncCFG) (w : List ℕ) (hw : w ∈ (toGrammar G).language)
    (a : ℕ) (ha : a ∈ w) :
    a ∈ (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ) := by
  have sub : ∀ (r : ContextFreeRule ℕ ℕ) {s t}, r.Rewrites s t →
      Symbol.terminal a ∈ t → Symbol.terminal a ∈ s ∨ Symbol.terminal a ∈ r.output := by
    intro r s t h
    induction h with
    | head xs =>
      intro hm
      exact (List.mem_append.mp hm).elim Or.inr
        (fun p => Or.inl (List.mem_cons_of_mem _ p))
    | cons x h ih =>
      intro hm
      rcases List.mem_cons.mp hm with h' | h'
      · exact Or.inl (List.mem_cons.mpr (.inl h'))
      · exact (ih h').imp_left (List.mem_cons_of_mem _)
  have aux : ∀ t, (toGrammar G).Derives [.nonterminal G.1] t →
      Symbol.terminal a ∈ t → Sum.inl a ∈ G.2.flatMap Prod.snd := by
    intro t hd
    induction hd with
    | refl => simp
    | tail _ hp ih =>
      obtain ⟨r,hr,hs⟩ := hp
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      intro hm
      rcases sub _ hs hm with h | h
      · exact ih h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      cases x with
      | inl b =>
        have e : b = a := by simpa [toSymbol] using he
        subst b
        exact List.mem_flatMap.mpr ⟨p,hp,hx⟩
      | inr b => simp [toSymbol] at he
  exact List.mem_map.mpr ⟨Sum.inl a, aux _ hw (List.mem_map_of_mem ha), rfl⟩

theorem alphabet_computable :
    Primrec (fun G : EncCFG => (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)) := by
  apply Primrec.list_map (g := fun _ (x : EncSym) => (Sum.casesOn x id id : ℕ))
    (Primrec.list_flatMap (g := fun _ (r : EncRule) => r.2) snd (Primrec₂.mk (snd.comp snd)))
  exact Primrec₂.mk (Primrec.sumCasesOn (g := fun _ x => x) (h := fun _ x => x)
    snd (Primrec₂.mk snd) (Primrec₂.mk snd))

theorem enumerator :
    ∃ L : List ℕ → ℕ → List (List ℕ), Primrec₂ L ∧
      ∀ (S : List ℕ) (n : ℕ) (w : List ℕ),
        w ∈ L S n ↔ w.length ≤ n ∧ ∀ a ∈ w, a ∈ S := by
  let step := fun (S : List ℕ) (v : ℕ × List (List ℕ)) =>
    [] :: S.flatMap (fun a => v.2.map (a :: ·))
  have hp : Primrec₂ step := by
    apply Primrec₂.mk
    apply Primrec.list_cons.comp (Primrec.const [])
    apply Primrec.list_flatMap (g := fun (p : List ℕ × ℕ × List (List ℕ)) (a : ℕ) =>
      p.2.2.map (a :: ·)) fst
    exact Primrec₂.mk (Primrec.list_map (g := fun p v => p.2 :: v)
      (snd.comp (snd.comp fst)) (Primrec₂.mk (list_cons.comp (snd.comp fst) snd)))
  let L := fun S n => Nat.rec (motive := fun _ => List (List ℕ)) [[]]
    (fun i R => step S (i,R)) n
  refine ⟨L, Primrec.nat_rec (Primrec.const [[]]) hp, ?_⟩
  intro S n w
  induction n generalizing w with
  | zero => cases w <;> simp [L]
  | succ n ih =>
    change w ∈ [] :: S.flatMap (fun a => (L S n).map (a :: ·)) ↔ _
    cases w with
    | nil => simp
    | cons a w =>
      simp only [List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_map,
        List.cons.injEq, ih, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨b,hb,y,⟨hy,hs⟩,rfl,rfl⟩
        exact ⟨hy,fun x hx => hx.elim (fun e => e.symm ▸ hb) (hs x)⟩
      · rintro ⟨h,hs⟩
        exact ⟨a,hs _ (Or.inl rfl),w,⟨h,fun x hx => hs x (Or.inr hx)⟩,rfl,rfl⟩

theorem width_computable :
    Primrec ((fun p : EncCFG × EncCFG => 2 ^ (p.1.2.length + p.2.2.length +
      (p.1.2.flatMap Prod.snd).length + (p.2.2.flatMap Prod.snd).length + 1)) : EncCFG × EncCFG → ℕ) := by
  have pow : Primrec (fun n : ℕ => (2:ℕ) ^ n) := by
    have h : Primrec₂ (fun (_ : ℕ) (n : ℕ) =>
        Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => x * 2) n) :=
      Primrec.nat_rec (g := fun _ p => p.2 * 2) (Primrec.const 1)
        (Primrec₂.mk (nat_mul.comp (snd.comp snd) (Primrec.const 2)))
    refine (h.comp Primrec.id Primrec.id).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      exact congrArg (· * 2) ih
  have fl : Primrec (fun G : EncCFG => (G.2.flatMap Prod.snd).length) :=
    list_length.comp (Primrec.list_flatMap (g := fun _ (r : EncRule) => r.2)
      snd (Primrec₂.mk (snd.comp snd)))
  exact pow.comp (nat_add.comp (nat_add.comp (nat_add.comp
    (nat_add.comp (list_length.comp (snd.comp fst)) (list_length.comp (snd.comp snd)))
      (fl.comp fst)) (fl.comp snd)) (Primrec.const 1))

-- A discrepancy at any length would now contradict the restriction on patterns.
theorem uniform_cutoff (h1 : H1) (h2 : H2) :
    ∃ B : EncCFG × EncCFG → ℕ, Computable B ∧
      ∀ G H : EncCFG, IsUnambiguous (toGrammar G) → IsUnambiguous (toGrammar H) →
        (∀ w : List ℕ, w.length ≤ B (G,H) →
          (w ∈ (toGrammar G).language ↔ w ∈ (toGrammar H).language)) →
        (toGrammar G).language = (toGrammar H).language := by
  obtain ⟨b,hb,hu⟩ := h1
  let K := fun p : EncCFG × EncCFG =>
    (2 : ℕ) ^ (p.1.2.length + p.2.2.length +
      (p.1.2.flatMap Prod.snd).length + (p.2.2.flatMap Prod.snd).length + 1)
  have hc : Primrec K := width_computable
  refine ⟨fun p => b (p,K p), hb.comp (Computable.id.pair hc.to_comp), ?_⟩
  intro G H hG hH hag
  let k := K (G,H)
  have htest := hu G H k hG hH
  have hlong : ∀ n : ℕ, ∀ U V : Finset (List ℕ),
      (∀ w, w ∈ U ↔ w.length = n ∧ w ∈ (toGrammar G).language) →
      (∀ w, w ∈ V ↔ w.length = n ∧ w ∈ (toGrammar H).language) →
      ∀ (M : DFA ℕ (Fin k)) (t : List (List ℕ → Prop)),
        (∀ p ∈ t, ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a) →
        t.length ≤ k + k →
        (U.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).card =
        (V.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).card := by
    apply htest
    intro n hn U V hU hV M t ht hl
    have he : U = V := by
      ext w
      rw [hU,hV]
      exact and_congr_right fun e => hag w (e.symm ▸ hn)
    rw [he]
  obtain ⟨L,_,hL⟩ := enumerator
  have finite : ∀ (G : EncCFG) (n : ℕ), ∃ U : Finset (List ℕ),
      ∀ w, w ∈ U ↔ w.length = n ∧ w ∈ (toGrammar G).language := by
    intro A n
    let S := (A.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)
    refine ⟨(L S n).toFinset.filter (fun w => w.length = n ∧ w ∈ (toGrammar A).language),?_⟩
    intro w
    rw [Finset.mem_filter, List.mem_toFinset, hL]
    exact ⟨And.right, fun h => ⟨⟨h.1.le,alphabet_support A w h.2⟩,h⟩⟩
  apply Language.ext
  intro x
  obtain ⟨U,hU⟩ := finite G x.length
  obtain ⟨V,hV⟩ := finite H x.length
  have he : U = V := by
    by_contra hne
    have hreg : ∀ M : DFA ℕ (Fin k), (U.filter fun w => w ∈ M.accepts).card =
        (V.filter fun w => w ∈ M.accepts).card := by
      intro M
      simpa using hlong _ U V hU hV M [] (by simp) (by simp)
    obtain ⟨M,t,ht,hl,hpos,hlt⟩ := h2 G H x.length hG hH U V hU hV hreg hne
    exact hlt (filtered_patterns (hlong _ U V hU hV M) t ht hl hpos)
  have hl := hU x
  rw [he,hV] at hl
  simpa using hl.symm
section Recursive

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem pr_ex {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecPred (fun a : α × β => p a.1 a.2)) :
    PrimrecPred (fun a => ∃ x ∈ f a, p a x) := by
  classical
  have h : Primrec₂ (fun a x => decide (p a x)) := Primrec₂.mk hp.decide
  exact ((Primrec.nat_lt.comp (Primrec.list_findIdx hf h) (Primrec.list_length.comp hf))).of_eq
    fun a => by simp [List.findIdx_lt_length]

theorem pr_all {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecPred (fun a : α × β => p a.1 a.2)) :
    PrimrecPred (fun a => ∀ x ∈ f a, p a x) := by
  exact (pr_ex (p := fun a x => ¬ p a x) hf hp.not).not.of_eq fun a => by simp

theorem pr_mem {f : α → β} {g : α → List β}
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun a => f a ∈ g a) := by
  exact (pr_ex (p := fun a x => x = f a) hg
    (Primrec.eq.comp Primrec.snd (hf.comp Primrec.fst))).of_eq fun a => by simp

theorem pr_impl {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

end Recursive

open Primrec

/- Primitive recursive membership for arbitrary encoded grammars.
   A table consists of pairs of a nonterminal and a subsequence of the input.
   Require the table to contain every consequence of a production whose
   output still lies among those subsequences. Rewinding a derivation shows
   that every closed table contains every derivable fact in the table domain.
   Conversely, the table of genuine facts is closed. Quantifying over all
   subtables gives a finite test even with empty productions and cycles. -/
set_option maxHeartbeats 2400000 in
theorem membership : PrimrecPred (fun p : EncCFG × List ℕ => p.2 ∈ (toGrammar p.1).language) := by
  let choices {α : Type} (l : List α) : List (List α) :=
    l.foldr (fun a L => L ++ L.map (a :: ·)) [[]]

  have choices_iff {α : Type} {l m : List α} : m ∈ choices l ↔ m.Sublist l := by
    induction l generalizing m with
    | nil => simp [choices]
    | cons a l ih =>
      change m ∈ choices l ++ (choices l).map (a :: ·) ↔ _
      simp only [List.mem_append, List.mem_map, ih]
      constructor
      · rintro (h | ⟨k, h, rfl⟩)
        · exact h.cons a
        · exact h.cons_cons a
      · intro h
        cases h with
        | cons _ h => exact Or.inl h
        | cons_cons _ h => exact Or.inr ⟨_, h, rfl⟩

  let atom (T : (List (ℕ × List ℕ))) (x : EncSym) : List (List ℕ) :=
    Sum.casesOn x (fun a => [[a]]) (fun A => T.flatMap fun p => if p.1 = A then [p.2] else [])

  let cat (U V : List (List ℕ)) : List (List ℕ) := U.flatMap fun u => V.map (u ++ ·)

  let spell (T : (List (ℕ × List ℕ))) (s : List EncSym) : List (List ℕ) :=
    s.foldr (fun x L => cat (atom T x) L) [[]]

  have mem_atom {T : (List (ℕ × List ℕ))} {A : ℕ} {v : (List ℕ)} :
      v ∈ atom T (.inr A) ↔ (A,v) ∈ T := by
    simp only [atom, List.mem_flatMap]
    constructor
    · rintro ⟨⟨B,w⟩, h, h'⟩
      by_cases e : B = A
      · subst B
        simp at h'
        rwa [h']
      · simp [e] at h'
    · exact fun h => ⟨(A,v), h, by simp⟩

  have mem_cat {U V : List (List ℕ)} {v : (List ℕ)} :
      v ∈ cat U V ↔ ∃ u ∈ U, ∃ w ∈ V, u ++ w = v := by
    simp [cat]

  have mem_cons {T : (List (ℕ × List ℕ))} {x : EncSym} {s : List EncSym} {v : (List ℕ)} :
      v ∈ spell T (x :: s) ↔ ∃ u ∈ atom T x, ∃ w ∈ spell T s, u ++ w = v :=
    mem_cat

  have mem_append {T : (List (ℕ × List ℕ))} {s t : List EncSym} {v : (List ℕ)} :
      v ∈ spell T (s ++ t) ↔ ∃ u ∈ spell T s, ∃ w ∈ spell T t, u ++ w = v := by
    induction s generalizing v with
    | nil => simp [spell]
    | cons a s ih =>
      simp only [List.cons_append, mem_cons, ih]
      constructor
      · rintro ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
        exact ⟨x ++ y, ⟨x,hx,y,hy,rfl⟩, z,hz, List.append_assoc ..⟩
      · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,rfl⟩
        exact ⟨x,hx,y ++ z,⟨y,hy,z,hz,rfl⟩,(List.append_assoc ..).symm⟩

  let back : Symbol ℕ ℕ → EncSym := fun
    | .terminal a => .inl a
    | .nonterminal A => .inr A

  have back_rule (r : EncRule) : (toRule r).output.map back = r.2 := by
    have h : back ∘ toSymbol = id := by funext a; cases a <;> rfl
    simp [toRule, List.map_map, h]

  let Closed (G : EncCFG) (w : (List ℕ)) (T : (List (ℕ × List ℕ))) : Prop :=
    ∀ r ∈ G.2, ∀ v ∈ spell T r.2, v ∈ choices w → (r.1,v) ∈ T

  have left_sub {u v w : (List ℕ)} (h : (u ++ v).Sublist w) : u.Sublist w :=
    (List.sublist_append_left u v).trans h

  have right_sub {u v w : (List ℕ)} (h : (u ++ v).Sublist w) : v.Sublist w :=
    (List.sublist_append_right u v).trans h

  -- Transport an interpretation backwards through a rewrite at any position.
  have rewind {G : EncCFG} {w : (List ℕ)} {T : (List (ℕ × List ℕ))} (hc : Closed G w T)
      {r : EncRule} (hr : r ∈ G.2) {s t : (List (Symbol ℕ ℕ))} (h : (toRule r).Rewrites s t)
      {v : (List ℕ)} (hs : v.Sublist w) (hv : v ∈ spell T (t.map back)) :
      v ∈ spell T (s.map back) := by
    induction h generalizing v with
    | head s =>
      rw [List.map_append, back_rule, mem_append] at hv
      obtain ⟨u,hu,z,hz,rfl⟩ := hv
      exact mem_cons.mpr ⟨u, mem_atom.mpr (hc r hr u hu (choices_iff.mpr (left_sub hs))), z, hz, rfl⟩
    | cons a h ih =>
      obtain ⟨u,hu,z,hz,rfl⟩ := mem_cons.mp hv
      exact mem_cons.mpr ⟨u, hu, z, ih (right_sub hs) hz, rfl⟩

  have literals (T : (List (ℕ × List ℕ))) (v : (List ℕ)) :
      v ∈ spell T ((v.map (Symbol.terminal : ℕ → Symbol ℕ ℕ)).map back) := by
    induction v with
    | nil => simp [spell]
    | cons a v ih => exact mem_cons.mpr ⟨[a], List.mem_singleton_self _, v, ih, rfl⟩

  have closed_contains {G : EncCFG} {w : (List ℕ)} {T : (List (ℕ × List ℕ))} (hc : Closed G w T)
      (h : w ∈ (toGrammar G).language) : (G.1,w) ∈ T := by
    have aux : ∀ s : (List (Symbol ℕ ℕ)), (toGrammar G).Derives s (w.map Symbol.terminal) →
        w ∈ spell T (s.map back) := by
      intro s hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl => exact literals T w
      | head hp _ ih =>
        obtain ⟨r,hr,he⟩ := hp
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
        exact rewind hc ha he (List.Sublist.refl w) ih
    have hw := aux [.nonterminal G.1] h
    obtain ⟨v,hv,z,hz,he⟩ := mem_cons.mp hw
    change z ∈ ([[]] : List (List ℕ)) at hz
    simp at hz
    subst z
    simp at he
    subst v
    exact mem_atom.mp hv

  have spell_sound {G : EncCFG} {T : (List (ℕ × List ℕ))}
      (hs : ∀ p ∈ T, (toGrammar G).Derives [.nonterminal p.1] (p.2.map Symbol.terminal))
      {s : List EncSym} {v : (List ℕ)} (hv : v ∈ spell T s) :
      (toGrammar G).Derives (s.map toSymbol) (v.map Symbol.terminal) := by
    induction s generalizing v with
    | nil =>
      simp [spell] at hv
      subst v
      exact .refl _
    | cons a s ih =>
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_cons.mp hv
      have hx' : (toGrammar G).Derives [toSymbol a] (x.map Symbol.terminal) := by
        cases a with
        | inl b =>
          change x ∈ ([[b]] : List (List ℕ)) at hx
          simp at hx
          subst x
          exact .refl _
        | inr A => exact hs (A,x) (mem_atom.mp hx)
      rw [List.map_append]
      exact (hx'.append_right (s.map toSymbol)).trans ((ih hy).append_left _)

  -- Every possible input of a production paired with each candidate word.
  let pool (G : EncCFG) (w : (List ℕ)) : (List (ℕ × List ℕ)) :=
    G.2.flatMap fun r => (choices w).map fun u => (r.1, u)

  have chart_iff (G : EncCFG) (w : (List ℕ)) :
      w ∈ (toGrammar G).language ↔
        ∀ T ∈ choices (pool G w), Closed G w T → (G.1,w) ∈ T := by
    classical
    refine ⟨fun h _ _ hc => closed_contains hc h, ?_⟩
    intro h
    let D : ℕ × (List ℕ) → Prop :=
      fun p => (toGrammar G).Derives [.nonterminal p.1] (p.2.map Symbol.terminal)
    let T := (pool G w).filter fun p => decide (D p)
    have hT : ∀ p, p ∈ T ↔ p ∈ pool G w ∧ D p := by
      intro p
      simp [T]
    have sound : ∀ p ∈ T, D p := fun p hp => ((hT p).mp hp).2
    have closed : Closed G w T := by
      intro r hr v hv hw
      refine (hT _).mpr ⟨List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨v,hw,rfl⟩⟩, ?_⟩
      have hprod : (toGrammar G).Produces [.nonterminal r.1] (r.2.map toSymbol) := by
        refine ⟨toRule r, List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩), ?_⟩
        simpa [toRule] using (ContextFreeRule.Rewrites.head (r := toRule r) [])
      exact hprod.single.trans (spell_sound sound hv)
    exact sound _ (h T (choices_iff.mpr List.filter_sublist) closed)

  -- Implement the finite quantifiers and the language products on encoded lists.
  have pr_choices {α : Type} [Primcodable α] : Primrec (choices (α := α)) := by
    apply Primrec.list_foldr (h := fun _ p => p.2 ++ p.2.map (p.1 :: ·)) Primrec.id (Primrec.const [[]])
    apply Primrec₂.mk
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (g := fun p x => p.2.1 :: x) (Primrec.snd.comp Primrec.snd)
        (Primrec₂.mk (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))

  have pr_atom : Primrec₂ atom := by
    apply Primrec₂.mk
    apply Primrec.sumCasesOn (f := fun p : (List (ℕ × List ℕ)) × EncSym => p.2)
      (g := fun _ a => [[a]]) (h := fun p A =>
        p.1.flatMap fun q => if q.1 = A then [q.2] else []) snd
    · exact Primrec₂.mk (list_cons.comp (list_cons.comp snd (const [])) (const []))
    · apply Primrec₂.mk
      apply Primrec.list_flatMap (g := fun (p : (List (ℕ × List ℕ) × EncSym) × ℕ) (q : ℕ × List ℕ) =>
        if q.1 = p.2 then [q.2] else [])
        (fst.comp fst)
      exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
        (list_cons.comp (snd.comp snd) (const [])) (const []))

  have pr_cat : Primrec₂ cat := by
    apply Primrec₂.mk
    apply Primrec.list_flatMap (g := fun (p : List (List ℕ) × List (List ℕ)) (u : List ℕ) =>
      p.2.map (u ++ ·)) fst
    apply Primrec₂.mk
    exact Primrec.list_map (g := fun (p : (List (List ℕ) × List (List ℕ)) × (List ℕ)) (v : List ℕ) =>
      p.2 ++ v) (snd.comp fst)
      (Primrec₂.mk (list_append.comp (snd.comp fst) snd))

  have pr_spell : Primrec₂ spell := by
    apply Primrec₂.mk
    apply Primrec.list_foldr (h := fun p q => cat (atom p.1 q.1) q.2) snd (const [[]])
    exact Primrec₂.mk (pr_cat.comp (pr_atom.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd))

  have pr_pool : Primrec₂ pool := by
    apply Primrec₂.mk
    apply Primrec.list_flatMap (g := fun (p : EncCFG × (List ℕ)) (r : EncRule) =>
      (choices p.2).map fun u => (r.1,u)) (snd.comp fst)
    apply Primrec₂.mk
    exact Primrec.list_map (g := fun (p : (EncCFG × List ℕ) × EncRule) (u : List ℕ) =>
      (p.2.1,u)) (pr_choices.comp (snd.comp fst))
      (Primrec₂.mk ((fst.comp (snd.comp fst)).pair snd))

  have pr_closed : PrimrecPred (fun t : (EncCFG × List ℕ) × List (ℕ × List ℕ) =>
      Closed t.1.1 t.1.2 t.2) := by
    unfold Closed
    apply pr_all (snd.comp (fst.comp fst))
    apply pr_all (pr_spell.comp (snd.comp fst) (snd.comp snd))
    apply pr_impl
    · exact pr_mem snd (pr_choices.comp (snd.comp (fst.comp (fst.comp fst))))
    · exact pr_mem ((fst.comp (snd.comp fst)).pair snd) (snd.comp (fst.comp fst))

  refine PrimrecPred.of_eq (p := fun p =>
    ∀ T ∈ choices (pool p.1 p.2), Closed p.1 p.2 T → (p.1.1,p.2) ∈ T)
    ?_ (fun p => (chart_iff p.1 p.2).symm)
  apply pr_all (pr_choices.comp (pr_pool.comp fst snd))
  exact pr_impl pr_closed (pr_mem ((fst.comp (fst.comp fst)).pair (snd.comp fst)) snd)

-- Run the membership tests over the two finite alphabets up to the cutoff.
theorem solve (h1 : H1) (h2 : H2) :
    ∃ f : EncCFG × EncCFG →. Bool, Partrec f ∧
      ∀ G H : EncCFG, IsUnambiguous (toGrammar G) → IsUnambiguous (toGrammar H) →
      ∃ b ∈ f (G,H), (b = true ↔ (toGrammar G).language = (toGrammar H).language) := by
  obtain ⟨B,hB,hstop⟩ := uniform_cutoff h1 h2
  obtain ⟨L,hL,hwords⟩ := enumerator
  let S := fun G : EncCFG => (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)
  have hS : Primrec S := alphabet_computable
  let same := fun p : (EncCFG × EncCFG) × ℕ =>
    ∀ w ∈ L (S p.1.1 ++ S p.1.2) p.2,
      (w ∈ (toGrammar p.1.1).language ↔ w ∈ (toGrammar p.1.2).language)
  have hs : PrimrecPred same := by
    apply pr_all (hL.comp (list_append.comp (hS.comp (fst.comp fst)) (hS.comp (snd.comp fst))) snd)
    have hfirst := membership.comp
      ((fst.comp (fst.comp (fst (α := (EncCFG × EncCFG) × ℕ) (β := List ℕ)))).pair snd)
    have hsecond := membership.comp
      ((snd.comp (fst.comp (fst (α := (EncCFG × EncCFG) × ℕ) (β := List ℕ)))).pair snd)
    exact ((pr_impl hfirst hsecond).and (pr_impl hsecond hfirst)).of_eq
      (fun _ => ⟨fun e => ⟨e.1,e.2⟩, fun e => ⟨e.mp,e.mpr⟩⟩)
  let f := fun p : EncCFG × EncCFG => decide (same (p,B p))
  have hf : Computable f := hs.decide.to_comp.comp (Computable.id.pair hB)
  refine ⟨_,hf.partrec,?_⟩
  intro G H hG hH
  refine ⟨f (G,H),Part.mem_some _,?_⟩
  change decide (same ((G,H),B (G,H))) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro h
    apply hstop G H hG hH
    intro w hw
    constructor
    · intro hx
      exact (h w ((hwords _ _ _).mpr ⟨hw,fun a ha =>
        List.mem_append.mpr (.inl (alphabet_support G w hx a ha))⟩)).mp hx
    · intro hx
      exact (h w ((hwords _ _ _).mpr ⟨hw,fun a ha =>
        List.mem_append.mpr (.inr (alphabet_support H w hx a ha))⟩)).mpr hx
  · intro he w _
    exact Iff.of_eq (congrArg (fun l : Language ℕ => w ∈ l) he)

theorem main : H1 → H2 → type_of% @OMA.S_unambiguous_cfg_equivalence.main := by
  exact solve

end OMA.R_unambiguous_cfg_equivalence_R1
