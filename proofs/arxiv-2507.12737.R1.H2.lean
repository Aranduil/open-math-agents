import OMAReductions.R_arxiv_2507_12737_R1
-- Credit: @Qwert-ly

section
open Finset SimpleGraph Classical
namespace Eight

variable {E V : Type} [DecidableEq E] [DecidableEq V]

private def fib (l : E → V) (S : Finset E) (x : V) := S.filter fun e => l e = x

omit [DecidableEq E] in
private lemma fm {l : E → V} {S : Finset E} {x : V} {e : E} :
    e ∈ fib l S x ↔ e ∈ S ∧ l e = x := mem_filter

private def Mat (l : E → V) (M : Finset E) := Set.InjOn l ↑M

private def Wins (l : E → V) {α : Type} [LinearOrder α] (p : E → α)
    (M : Finset E) (e : E) := ∃ f ∈ M, l f = l e ∧ p f ≤ p e

-- Deferred acceptance. A first choice on the left permanently rules out
-- every worse offer at its right endpoint.
private lemma stable {α β : Type} [LinearOrder α] [LinearOrder β]
    (l r : E → V) (p : E → α) (q : E → β)
    (hp : Function.Injective p) (hq : Function.Injective q) (S : Finset E) :
    ∃ M ⊆ S, Mat l M ∧ Mat r M ∧ ∀ e ∈ S, Wins l p M e ∨ Wins r q M e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let A := S.filter fun e => ∀ f ∈ S, l f = l e → p e ≤ p f
    by_cases h : ∃ e ∈ A, ∃ f ∈ S, r e = r f ∧ q e < q f
    · obtain ⟨e, he, f, hf, hr, hqf⟩ := h
      obtain ⟨hes, hpe⟩ := mem_filter.mp he
      obtain ⟨M, hm, ml, mr, hw⟩ := ih _ (erase_ssubset hf)
      refine ⟨M, hm.trans (erase_subset _ _), ml, mr, fun g hg => ?_⟩
      by_cases hgf : g = f
      · subst g
        right
        rcases hw e (mem_erase.mpr ⟨fun t => hqf.ne (congrArg q t), hes⟩) with
          ⟨a, ha, hal, hpa⟩ | ⟨a, ha, har, hqa⟩
        · have hae := hp (le_antisymm hpa (hpe a (mem_of_mem_erase (hm ha)) hal))
          exact ⟨a, ha, hae ▸ hr, by rw [hae]; exact hqf.le⟩
        · exact ⟨a, ha, har.trans hr, hqa.trans hqf.le⟩
      exact hw g (mem_erase.mpr ⟨hgf, hg⟩)
    · push Not at h
      refine ⟨A, filter_subset _ _, ?_, ?_, ?_⟩
      · intro e he f hf hef
        obtain ⟨he, pe⟩ := mem_filter.mp he
        obtain ⟨hf, pf⟩ := mem_filter.mp hf
        exact hp (le_antisymm (pe f hf hef.symm) (pf e he hef))
      · intro e he f hf hef
        exact hq (le_antisymm (h f hf e (mem_filter.mp he).1 hef.symm)
          (h e he f (mem_filter.mp hf).1 hef))
      · intro e he
        obtain ⟨f, hf, hmin⟩ := exists_min_image (fib l S (l e)) p ⟨e, fm.mpr ⟨he, rfl⟩⟩
        obtain ⟨hs, hl⟩ := fm.mp hf
        exact Or.inl ⟨f, mem_filter.mpr ⟨hs, fun a ha hla =>
          hmin a (fm.mpr ⟨ha, hla.trans hl⟩)⟩, hl, hmin e (fm.mpr ⟨he, rfl⟩)⟩


variable [Fintype E]

private lemma chooseMatch (l r : E → V) (p q : E → ℕ) (S : Finset E) :
    ∃ M ⊆ S, Mat l M ∧ Mat r M ∧ ∀ e ∈ S, Wins l p M e ∨ Wins r q M e := by
  let t := Fintype.equivFin E
  let key (a : E → ℕ) (e : E) := toLex (a e, t e)
  have inj (a : E → ℕ) : Function.Injective (key a) :=
    fun _ _ h => t.injective (congrArg (fun z => (ofLex z).2) h)
  obtain ⟨M, h, hl, hr, hw⟩ := stable l r _ _ (inj p) (inj q) S
  refine ⟨M, h, hl, hr, fun e he => ?_⟩
  rcases hw e he with ⟨f, hf, a, b⟩ | ⟨f, hf, a, b⟩
  · exact Or.inl ⟨f, hf, a, Prod.Lex.monotone_fst _ _ b⟩
  · exact Or.inr ⟨f, hf, a, Prod.Lex.monotone_fst _ _ b⟩

variable [Fintype V]

omit [Fintype E] in
private lemma requests (S : Finset E) (l r : E → V) {d : ℕ} (hd : 0 < d)
    (hr : ∀ v, (fib r S v).card ≤ d) :
    ∃ A ⊆ S, Mat r A ∧ ∀ x, d ≤ (fib l S x).card → ∃ e ∈ A, l e = x := by
  let X := {x : V // d ≤ (fib l S x).card}
  let N (x : X) := (fib l S x.val).image r
  have hall : ∀ U : Finset X, U.card ≤ (U.biUnion N).card := by
    intro U
    let T := S.filter fun e => l e ∈ U.image Subtype.val
    have lo : U.card * d ≤ T.card := by
      unfold T
      rw [← sum_card_fiberwise_eq_card_filter, ← card_image_of_injective U Subtype.val_injective,
        ← sum_const_nat (s := U.image Subtype.val) (m := d) (f := fun _ => d) (by simp)]
      apply sum_le_sum
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact a.property
    have hi : T.card ≤ (U.biUnion N).card * d := by
      have maps : Set.MapsTo r ↑T ↑(U.biUnion N) := by
        intro e he
        obtain ⟨hs, hu⟩ := mem_filter.mp he
        obtain ⟨a, ha, h⟩ := mem_image.mp hu
        exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨e, fm.mpr ⟨hs, h.symm⟩, rfl⟩⟩
      rw [card_eq_sum_card_fiberwise maps]
      exact (sum_le_sum (g := fun _ => d) fun v _ =>
        (card_le_card (filter_subset_filter _ (filter_subset _ S))).trans (hr v)).trans
          (by simp)
    exact Nat.le_of_mul_le_mul_right (lo.trans hi) hd
  obtain ⟨f, hf, hn⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  choose g hg heq using fun x => mem_image.mp (hn x)
  refine ⟨univ.image g, ?_, ?_, fun v hv => ⟨g ⟨v,hv⟩, mem_image_of_mem _ (mem_univ _),
    (fm.mp (hg _)).2⟩⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact (fm.mp (hg x)).1
  · intro a ha b hb h
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    rw [heq, heq] at h
    exact congrArg g (hf h)

private lemma cover (S : Finset E) (l r : E → V) {d : ℕ} (hd : 0 < d)
    (hl : ∀ v, (fib l S v).card ≤ d) (hr : ∀ v, (fib r S v).card ≤ d) :
    ∃ M ⊆ S, Mat l M ∧ Mat r M ∧
      (∀ x, d ≤ (fib l S x).card → ∃ e ∈ M, l e = x) ∧
      (∀ x, d ≤ (fib r S x).card → ∃ e ∈ M, r e = x) := by
  obtain ⟨A, ha, ma, ca⟩ := requests S l r hd hr
  obtain ⟨B, hb, mb, cb⟩ := requests S r l hd hl
  obtain ⟨M, hm, ml, mr, hw⟩ := chooseMatch l r (fun e => if e ∈ B then 0 else 1)
    (fun e => if e ∈ A then 0 else 1) S
  refine ⟨M, hm, ml, mr, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := ca x hx
    rcases hw e (ha he) with ⟨f, hf, h, _⟩ | ⟨f, hf, h, w⟩
    · exact ⟨f, hf, h⟩
    · have hf' : f ∈ A := by simpa [he] using w
      exact ⟨f, hf, congrArg l (ma hf' he h)⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := cb x hx
    rcases hw e (hb he) with ⟨f, hf, h, w⟩ | ⟨f, hf, h, _⟩
    · have hf' : f ∈ B := by simpa [he] using w
      exact ⟨f, hf, congrArg r (mb hf' he h)⟩
    · exact ⟨f, hf, h⟩


private def Proper {C : Type} (l : E → V) (S : Finset E) (c : E → C) :=
  ∀ e ∈ S, ∀ f ∈ S, l e = l f → c e = c f → e = f

omit [Fintype E] [Fintype V] in
omit [DecidableEq V] in
private lemma combine {C : Type} {S M : Finset E} {l : E → V} {c : E → C} {a : C}
    (hm : Mat l M) (hp : Proper l (S \ M) c) (ha : ∀ e ∈ S \ M, c e ≠ a) :
    Proper l S (fun e => if e ∈ M then a else c e) := by
  intro e he f hf h eq
  dsimp only at eq
  split_ifs at eq with u v v
  · exact hm u v h
  · exact absurd eq.symm (ha f (mem_sdiff.mpr ⟨hf,v⟩))
  · exact absurd eq (ha e (mem_sdiff.mpr ⟨he,u⟩))
  · exact hp _ (mem_sdiff.mpr ⟨he,u⟩) _ (mem_sdiff.mpr ⟨hf,v⟩) h eq

omit [Fintype E] [Fintype V] in
private lemma dropDeg {S M : Finset E} {l : E → V} {d : ℕ} (hl : ∀ v, (fib l S v).card ≤ d+1)
    (hc : ∀ v, d+1 ≤ (fib l S v).card → ∃ e ∈ M, l e = v)
    (hm : M ⊆ S) (v : V) : (fib l (S \ M) v).card ≤ d := by
  have sub : fib l (S \ M) v ⊆ fib l S v := filter_subset_filter _ sdiff_subset
  by_cases h : d+1 ≤ (fib l S v).card
  · obtain ⟨e, he, rfl⟩ := hc v h
    have := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨e, fm.mpr ⟨hm he,rfl⟩, fun t => (mem_sdiff.mp (fm.mp t).1).2 he⟩)
    exact Nat.le_of_lt_succ (lt_of_lt_of_le this (hl _))
  exact (card_le_card sub).trans (by omega)

private lemma konig (l r : E → V) (d : ℕ) (S : Finset E)
    (hl : ∀ v, (fib l S v).card ≤ d) (hr : ∀ v, (fib r S v).card ≤ d) :
    ∃ c : E → ℕ, Proper l S c ∧ Proper r S c ∧ ∀ e ∈ S, c e < d := by
  induction d generalizing S with
  | zero =>
    have no (e) (he : e ∈ S) := (Nat.not_lt_of_ge (hl (l e)))
      (card_pos.mpr ⟨e, fm.mpr ⟨he,rfl⟩⟩)
    exact ⟨fun _ => 0, fun e he => (no e he).elim, fun e he => (no e he).elim,
      fun e he => (no e he).elim⟩
  | succ d ih =>
    obtain ⟨M, hm, ml, mr, cl, cr⟩ := cover S l r (Nat.succ_pos d) hl hr
    obtain ⟨c, pl, pr, b⟩ := ih _ (dropDeg hl cl hm) (dropDeg hr cr hm)
    have ne := fun e he => (b e he).ne
    refine ⟨_, combine ml pl ne, combine mr pr ne, fun e he => ?_⟩
    split
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (b e (mem_sdiff.mpr ⟨he, by assumption⟩))

private def ahead (l : E → V) (p : E → ℕ) (S : Finset E) (e : E) :=
  S.filter fun f => l f = l e ∧ p f ≤ p e

omit [Fintype V] in
private lemma lists (l r : E → V) (p q : E → ℕ) (S : Finset E)
    (L : E → Finset (Fin 8))
    (h : ∀ e ∈ S, (ahead l p S e).card + (ahead r q S e).card ≤ (L e).card + 1) :
    ∃ c : E → Fin 8, Proper l S c ∧ Proper r S c ∧ ∀ e ∈ S, c e ∈ L e := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have pos (u : E → V) (w : E → ℕ) : 0 < (ahead u w S a).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,rfl,le_rfl⟩⟩
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (L a).card by
        have := h a ha
        have := pos l p
        have := pos r q
        omega)
      obtain ⟨M, hm, ml, mr, hw⟩ := chooseMatch l r p q (S.filter fun e => i ∈ L e)
      have sm : S \ M ⊂ S := by
        apply (ssubset_iff_of_subset sdiff_subset).mpr
        have t : M.Nonempty := by
          rcases hw a (mem_filter.mpr ⟨ha,hi⟩) with ⟨f,hf,_⟩ | ⟨f,hf,_⟩ <;> exact ⟨f,hf⟩
        obtain ⟨f,hf⟩ := t
        exact ⟨f,(mem_filter.mp (hm hf)).1,fun z => (mem_sdiff.mp z).2 hf⟩
      have sub (u : E → V) (w : E → ℕ) (e : E) :
          ahead u w (S \ M) e ⊆ ahead u w S e := filter_subset_filter _ sdiff_subset
      have dec (u : E → V) (w : E → ℕ) (e : E) (t : Wins u w M e) :
          (ahead u w (S \ M) e).card < (ahead u w S e).card := by
        obtain ⟨f,hf,b⟩ := t
        exact card_lt_card ((ssubset_iff_of_subset (sub u w e)).mpr
          ⟨f,mem_filter.mpr ⟨(mem_filter.mp (hm hf)).1,b⟩,
            fun z => (mem_sdiff.mp (mem_filter.mp z).1).2 hf⟩)
      have bound (e) (he : e ∈ S \ M) :
          (ahead l p (S \ M) e).card + (ahead r q (S \ M) e).card ≤ ((L e).erase i).card + 1 := by
        have es := (mem_sdiff.mp he).1
        have := h e es
        have := card_le_card (sub l p e)
        have := card_le_card (sub r q e)
        by_cases b : i ∈ L e
        · rw [card_erase_of_mem b]
          rcases hw e (mem_filter.mpr ⟨es,b⟩) with t|t
          · have := dec l p e t
            omega
          · have := dec r q e t
            omega
        rw [erase_eq_of_notMem b]
        omega
      obtain ⟨c, pl, pr, b⟩ := ih _ sm (fun e => (L e).erase i) bound
      have ne := fun e he => (mem_erase.mp (b e he)).1
      refine ⟨_, combine ml pl ne, combine mr pr ne, fun e he => ?_⟩
      split
      · exact (mem_filter.mp (hm (by assumption))).2
      · exact (mem_erase.mp (b e (mem_sdiff.mpr ⟨he,by assumption⟩))).2
    · simp only [not_nonempty_iff_eq_empty] at hs
      subst S
      exact ⟨fun _ => 0, by simp [Proper], by simp [Proper], by simp⟩


private def pref (l : E → V) (b : V → ℕ) (M : Finset E) (c : E → ℕ) (e : E) :=
  if e ∈ M then (if b (l e) = 1 then 0 else 4) else c e + 1

omit [Fintype E] [Fintype V] in
private lemma rankBound {l : E → V} {S M : Finset E} {c : E → ℕ} {b : V → ℕ}
    (hm : Mat l M) (hc : Proper l (S \ M) c) (bc : ∀ e ∈ S \ M, c e < 3)
    (e : E) (he : e ∉ M) (es : e ∈ S) :
    (ahead l (pref l b M c) S e).card ≤ c e + 1 + b (l e) := by
  let A := ahead l (pref l b M c) S e
  have base : (A \ M).card ≤ c e + 1 := by
    rw [← card_range (c e + 1)]
    apply card_le_card_of_injOn c
    · intro f hf
      obtain ⟨ha, hn⟩ := mem_sdiff.mp hf
      have h := (mem_filter.mp ha).2.2
      simp only [pref, if_neg hn, if_neg he] at h
      exact mem_range.mpr (by omega)
    · intro f hf g hg eq
      obtain ⟨fa, fn⟩ := mem_sdiff.mp hf
      obtain ⟨ga, gn⟩ := mem_sdiff.mp hg
      obtain ⟨fs, fl, _⟩ := mem_filter.mp fa
      obtain ⟨gs, gl, _⟩ := mem_filter.mp ga
      exact hc f (mem_sdiff.mpr ⟨fs,fn⟩) g (mem_sdiff.mpr ⟨gs,gn⟩) (fl.trans gl.symm) eq
  have ex : (A ∩ M).card ≤ b (l e) := by
    by_cases hb : b (l e) = 1
    · rw [hb]
      apply card_le_one.mpr
      intro f hf g hg
      obtain ⟨fa, fn⟩ := mem_inter.mp hf
      obtain ⟨ga, gn⟩ := mem_inter.mp hg
      exact hm fn gn ((mem_filter.mp fa).2.1.trans (mem_filter.mp ga).2.1.symm)
    · suffices A ∩ M = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨fa, fn⟩ := mem_inter.mp hf
      obtain ⟨_, fl, h⟩ := mem_filter.mp fa
      simp only [pref, if_pos fn, if_neg he, fl, if_neg hb] at h
      have := bc e (mem_sdiff.mpr ⟨es,he⟩)
      omega
  change A.card ≤ _
  exact (card_sdiff_add_card_inter A M).symm.le.trans (Nat.add_le_add base ex)

omit [Fintype E] [Fintype V] in
private lemma rankFirst {l : E → V} {S M : Finset E} {c : E → ℕ} {b : V → ℕ}
    (hm : Mat l M) (e : E) (he : e ∈ M) (hb : b (l e) = 1) :
    (ahead l (pref l b M c) S e).card ≤ 1 := by
  have only (f) (hf : f ∈ ahead l (pref l b M c) S e) : f = e := by
    obtain ⟨_, hl, h⟩ := mem_filter.mp hf
    apply hm _ he hl
    by_contra hn
    simp [pref, he, hb, show f ∉ M from hn] at h
  exact card_le_one.mpr fun f hf g hg => (only f hf).trans (only g hg).symm

-- Ordinary vertices have degree at most three. At the other vertices
-- we have one more available color and allow one more edge.
private lemma finishLists (S : Finset E) (l r : E → V) (b : V → ℕ)
    (hb : ∀ v, b v ≤ 1)
    (hl : ∀ v, (fib l S v).card ≤ 3 + b v) (hr : ∀ v, (fib r S v).card ≤ 3 + b v)
    (L : E → Finset (Fin 8)) (hL : ∀ e ∈ S, 3 + b (l e) + b (r e) ≤ (L e).card) :
    ∃ c : E → Fin 8, Proper l S c ∧ Proper r S c ∧ ∀ e ∈ S, c e ∈ L e := by
  have h4 (u : E → V) (h : ∀ v, (fib u S v).card ≤ 3 + b v) (v) :
      (fib u S v).card ≤ 4 := by have := h v; have := hb v; omega
  obtain ⟨N, hn, nl, nr, cl, cr⟩ := cover S l r (by decide : 0 < 4) (h4 l hl) (h4 r hr)
  let M := N.filter fun e => b (l e) = 1 ∨ b (r e) = 1
  have mn : M ⊆ N := filter_subset _ _
  have ml : Mat l M := fun _ ha _ hd => nl (mn ha) (mn hd)
  have mr : Mat r M := fun _ ha _ hd => nr (mn ha) (mn hd)
  have dl : ∀ v, (fib l (S \ M) v).card ≤ 3 := by
    apply dropDeg (h4 l hl) _ (mn.trans hn)
    intro v hv
    obtain ⟨e, he, rfl⟩ := cl v hv
    exact ⟨e, mem_filter.mpr ⟨he,Or.inl (by have := hl (l e); have := hb (l e); omega)⟩,rfl⟩
  have dr : ∀ v, (fib r (S \ M) v).card ≤ 3 := by
    apply dropDeg (h4 r hr) _ (mn.trans hn)
    intro v hv
    obtain ⟨e, he, rfl⟩ := cr v hv
    exact ⟨e, mem_filter.mpr ⟨he,Or.inr (by have := hr (r e); have := hb (r e); omega)⟩,rfl⟩
  obtain ⟨c, pl, pr, bc⟩ := konig l r 3 _ dl dr
  let d := fun e => 2 - c e
  have pd : Proper r (S \ M) d := by
    intro e he f hf eq h
    apply pr e he f hf eq
    unfold d at h
    have := bc e he
    have := bc f hf
    omega
  apply lists l r (pref l b M c) (pref r b M d)
  intro e es
  have := hL e es
  by_cases he : e ∈ M
  · have bd (u : E → V) (p : E → ℕ) : (ahead u p S e).card ≤ (fib u S (u e)).card :=
      card_le_card fun _ hf => fm.mpr ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2.1⟩
    rcases (mem_filter.mp he).2 with h|h
    · have := rankFirst (S := S) (c := c) ml e he h
      have := (bd r (pref r b M d)).trans (hr (r e))
      omega
    · have := rankFirst (S := S) (c := d) mr e he h
      have := (bd l (pref l b M c)).trans (hl (l e))
      omega
  · have := rankBound (b := b) ml pl bc e he es
    have := rankBound (b := b) mr pd (by intro f _; unfold d; omega) e he es
    have := bc e (mem_sdiff.mpr ⟨es, he⟩)
    unfold d at *
    omega


end Eight

namespace Eight
variable {V : Type} [DecidableEq V]

private def star (S : Finset (Sym2 V)) (v : V) := S.filter fun e => v ∈ e

private lemma sm {S : Finset (Sym2 V)} {e : Sym2 V} {v : V} :
    e ∈ star S v ↔ e ∈ S ∧ v ∈ e := mem_filter

private lemma monoStar {S T : Finset (Sym2 V)} (h : S ⊆ T) (v) : star S v ⊆ star T v :=
  filter_subset_filter _ h

private lemma starDiff (S T : Finset (Sym2 V)) (v) :
    star (S \ T) v = star S v \ star T v := by
  ext e
  simp only [sm,mem_sdiff]
  tauto

omit [DecidableEq V] in
private lemma two {e : Sym2 V} {x y : V} (h : e = s(x,y)) {z : V} :
    z ∈ e ↔ z = x ∨ z = y := by rw [h, Sym2.mem_iff]

private def range3 : Finset (Fin 8) := {0,1,2}
private lemma size3 : range3.card = 3 := by decide

private def Legal (S : Finset (Sym2 V)) (c : Sym2 V → Fin 8) :=
  (∀ e ∈ S, c e ∈ range3) ∧ ∀ v, Set.InjOn c ↑(star S v)

private lemma fresh {A B : Finset (Fin 8)} (h : A.card + B.card < 3) :
    ∃ i ∈ range3, i ∉ A ∧ i ∉ B := by
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < range3.card from (card_union_le _ _).trans_lt (by rw [size3]; exact h))
  exact ⟨i, hi, fun a => hn (mem_union_left _ a), fun b => hn (mem_union_right _ b)⟩

private lemma addEdge {S : Finset (Sym2 V)} {c : Sym2 V → Fin 8} (hc : Legal S c)
    {e : Sym2 V} {u v : V} (he : e = s(u,v)) (_hn : e ∉ S)
    (h : (star S u).card + (star S v).card < 3) :
    ∃ d, Legal (insert e S) d := by
  obtain ⟨i,hi,hu,hv⟩ := fresh (A := (star S u).image c) (B := (star S v).image c)
    ((Nat.add_le_add card_image_le card_image_le).trans_lt h)
  have avoid (w) (hw : w ∈ e) (f) (hf : f ∈ star S w) : c f ≠ i := by
    intro eq
    rcases (two he).mp hw with rfl|rfl
    · exact hu (mem_image.mpr ⟨f,hf,eq⟩)
    · exact hv (mem_image.mpr ⟨f,hf,eq⟩)
  refine ⟨fun f => if f = e then i else c f, ?_, ?_⟩
  · intro f hf
    dsimp only
    split
    · exact hi
    · exact hc.1 _ ((mem_insert.mp hf).resolve_left (by assumption))
  · intro w f hf g hg eq
    obtain ⟨fs,fw⟩ := sm.mp hf
    obtain ⟨gs,gw⟩ := sm.mp hg
    dsimp only at eq
    split_ifs at eq with a b b
    · exact a.trans b.symm
    · subst f
      exact absurd eq.symm (avoid w fw g (sm.mpr ⟨(mem_insert.mp gs).resolve_left b,gw⟩))
    · subst g
      exact absurd eq (avoid w gw f (sm.mpr ⟨(mem_insert.mp fs).resolve_left a,fw⟩))
    · exact hc.2 w (sm.mpr ⟨(mem_insert.mp fs).resolve_left a,fw⟩)
        (sm.mpr ⟨(mem_insert.mp gs).resolve_left b,gw⟩) eq

variable [Fintype V]

private lemma cut (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 5) :
    ∃ (b : V → Bool) (I : Finset (Sym2 V)), I ⊆ G.edgeFinset ∧
      (∀ v, (star I v).card ≤ 2) ∧
      ∀ e ∈ G.edgeFinset \ I, ∃ x y, e = s(x,y) ∧ b x = false ∧ b y = true := by
  let same (b : V → Bool) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, b x = b y
  let inside (b : V → Bool) := G.edgeFinset.filter (same b)
  obtain ⟨b, _, opt⟩ := exists_min_image (univ : Finset (V → Bool)) (fun b => (inside b).card)
    univ_nonempty
  refine ⟨b,inside b,filter_subset _ _,?_,?_⟩
  · intro v
    let d := fun x => if x = v then !(b x) else b x
    have sub : inside d ⊆ (inside b \ star (inside b) v) ∪
        (G.incidenceFinset v \ star (inside b) v) := by
      intro e he
      obtain ⟨hg,hs⟩ := mem_filter.mp he
      by_cases hv : v ∈ e
      · apply mem_union_right
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
        have adj : G.Adj v w := mem_edgeFinset.mp hg
        refine mem_sdiff.mpr ⟨(G.mem_incidenceFinset v _).mpr
          ((G.mem_incidenceSet v w).mpr adj),fun h => ?_⟩
        have h1 := hs v (Sym2.mem_mk_left _ _) w (Sym2.mem_mk_right _ _)
        have h2 := (mem_filter.mp (sm.mp h).1).2 v (Sym2.mem_mk_left _ _) w (Sym2.mem_mk_right _ _)
        simp [d, adj.ne.symm, h2] at h1
      · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hg,?_⟩,fun h => hv (sm.mp h).2⟩)
        intro x hx y hy
        have nx : x ≠ v := fun h => hv (h ▸ hx)
        have ny : y ≠ v := fun h => hv (h ▸ hy)
        simpa [d,nx,ny] using hs x hx y hy
    have si : star (inside b) v ⊆ G.incidenceFinset v := by
      intro e he
      obtain ⟨hi, hv⟩ := sm.mp he
      obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact (G.mem_incidenceFinset v _).mpr ((G.mem_incidenceSet v w).mpr
        (mem_edgeFinset.mp (mem_filter.mp hi).1))
    have := (opt d (mem_univ _)).trans ((card_le_card sub).trans (card_union_le _ _))
    have := card_sdiff_add_card_eq_card si
    have := card_sdiff_add_card_eq_card (show star (inside b) v ⊆ inside b from filter_subset _ _)
    have := G.card_incidenceFinset_eq_degree v
    have := deg v
    omega
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have ne : b x ≠ b y := by
        intro h
        obtain ⟨hg,hn⟩ := mem_sdiff.mp he
        apply hn
        refine mem_filter.mpr ⟨hg,?_⟩
        intro a ha c hc
        rw [Sym2.mem_iff] at ha hc
        rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> first | rfl | exact h | exact h.symm
      cases hx : b x <;> cases hy : b y
      · exact absurd (hx.trans hy.symm) ne
      · exact ⟨x,y,rfl,hx,hy⟩
      · exact ⟨y,x,Sym2.eq_swap,hy, hx⟩
      · exact absurd (hx.trans hy.symm) ne


private lemma starDeg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (star G.edgeFinset v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [sm, mem_edgeFinset, G.mem_incidenceFinset]
  rfl

omit [Fintype V] in
private lemma small (I : Finset (Sym2 V)) (hi : ∀ v, (star I v).card ≤ 2) :
    ∃ c, Legal I c := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp [star]⟩
  | @insert e S he ih =>
    obtain ⟨c,hc⟩ := ih fun v => (card_le_card (monoStar (subset_insert e S) v)).trans (hi v)
    have b (v) (hv : v ∈ e) : (star S v).card ≤ 1 := by
      have lt := card_lt_card ((ssubset_iff_of_subset (monoStar (subset_insert e S) v)).mpr
        ⟨e,sm.mpr ⟨mem_insert_self _ _,hv⟩,fun h => he (sm.mp h).1⟩)
      have := hi v
      omega
    induction e using Sym2.ind with
    | _ x y =>
      exact addEdge hc (u := x) (v := y) rfl he (by
        have := b x (Sym2.mem_mk_left _ _)
        have := b y (Sym2.mem_mk_right _ _)
        omega)

omit [Fintype V] in
private lemma seed (I M : Finset (Sym2 V)) (hi : ∀ v, (star I v).card ≤ 2)
    (hm : ∀ v, (star M v).card ≤ 1)
    (hz : ∀ e ∈ M, ∃ v ∈ e, (star I v).card = 0) :
    ∃ c, Legal (I ∪ M) c := by
  induction M using Finset.induction_on with
  | empty => simpa using small I hi
  | @insert e S he ih =>
    obtain ⟨c,hc⟩ := ih (fun v => (card_le_card (monoStar (subset_insert e S) v)).trans (hm v))
      fun f hf => hz f (mem_insert_of_mem hf)
    obtain ⟨x,hx,zer⟩ := hz e (mem_insert_self _ _)
    have ne : e ∉ I ∪ S := by
      intro h
      have : 0 < (star I x).card := card_pos.mpr
        ⟨e,sm.mpr ⟨(mem_union.mp h).resolve_right he,hx⟩⟩
      omega
    have b (v) (hv : v ∈ e) : (star (I ∪ S) v).card ≤ (star I v).card := by
      apply card_le_card
      intro f hf
      obtain ⟨h, hw⟩ := sm.mp hf
      refine sm.mpr ⟨(mem_union.mp h).resolve_right (fun fs => ?_),hw⟩
      have fe := card_le_one.mp (hm v) f (sm.mpr ⟨mem_insert_of_mem fs,hw⟩)
        e (sm.mpr ⟨mem_insert_self _ _,hv⟩)
      exact he (fe ▸ fs)
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
    rw [union_insert]
    exact addEdge hc hy ne (by
      have := b x hx
      have := b y ((two hy).mpr (Or.inr rfl))
      have := hi y
      omega)

private def Sides (S : Finset (Sym2 V)) (b : V → Bool) (l r : Sym2 V → V) :=
  ∀ e ∈ S, e = s(l e,r e) ∧ b (l e) = false ∧ b (r e) = true

omit [Fintype V] in
private lemma sideStar {S : Finset (Sym2 V)} {b : V → Bool} {l r : Sym2 V → V}
    (h : Sides S b l r) (v : V) :
    star S v = fib l S v ∨ star S v = fib r S v := by
  cases hv : b v
  · left
    ext e
    rw [sm,fm]
    refine and_congr_right fun he => ?_
    rw [two (h e he).1]
    exact or_iff_left (fun eq => by have := (h e he).2.2; rw [← eq,hv] at this; contradiction)
      |>.trans eq_comm
  · right
    ext e
    rw [sm,fm]
    refine and_congr_right fun he => ?_
    rw [two (h e he).1]
    exact or_iff_right (fun eq => by have := (h e he).2.1; rw [← eq,hv] at this; contradiction)
      |>.trans eq_comm

omit [Fintype V] in
private lemma sideSub {S : Finset (Sym2 V)} {b : V → Bool} {l r : Sym2 V → V}
    (h : Sides S b l r) (v : V) :
    fib l S v ⊆ star S v ∧ fib r S v ⊆ star S v := by
  constructor <;> intro e he <;> obtain ⟨hs,rfl⟩ := fm.mp he
  · exact sm.mpr ⟨hs,(two (h e hs).1).mpr (Or.inl rfl)⟩
  · exact sm.mpr ⟨hs,(two (h e hs).1).mpr (Or.inr rfl)⟩

private lemma start (F I : Finset (Sym2 V)) (hi : ∀ v, (star I v).card ≤ 2)
    (deg : ∀ v, (star F v).card ≤ 5) (sub : I ⊆ F)
    {b : V → Bool} {l r : Sym2 V → V} (side : Sides (F \ I) b l r) :
    ∃ S, I ⊆ S ∧ S ⊆ F ∧ (∃ c, Legal S c) ∧ ∀ v, (star (F \ S) v).card ≤ 4 := by
  let T := F \ I
  have d (v) : (star T v).card ≤ 5 := (card_le_card (monoStar sdiff_subset v)).trans (deg v)
  obtain ⟨N, hn, nl, nr, cl, cr⟩ := cover T l r (by decide : 0 < 5)
    (fun v => (card_le_card (sideSub side v).1).trans (d v))
    (fun v => (card_le_card (sideSub side v).2).trans (d v))
  let M := N.filter fun e => ∃ v ∈ e, (star I v).card = 0
  have mn : M ⊆ N := filter_subset _ _
  have ns : Sides N b l r := fun e he => side e (hn he)
  have one (v) : (star M v).card ≤ 1 := by
    apply (card_le_card (monoStar mn v)).trans
    rcases sideStar ns v with h|h <;> rw [h] <;> apply card_le_one.mpr <;> intro e he f hf
    · exact nl (fm.mp he).1 (fm.mp hf).1 ((fm.mp he).2.trans (fm.mp hf).2.symm)
    · exact nr (fm.mp he).1 (fm.mp hf).1 ((fm.mp he).2.trans (fm.mp hf).2.symm)
  refine ⟨I ∪ M,subset_union_left,union_subset sub (mn.trans (hn.trans sdiff_subset)),
    seed I M hi one (fun _ h => (mem_filter.mp h).2),fun v => ?_⟩
  have s : star (F \ (I ∪ M)) v ⊆ star T v :=
    monoStar (sdiff_subset_sdiff (Subset.refl _) subset_union_left) v
  by_cases hv : 5 ≤ (star T v).card
  · have z : (star I v).card = 0 := by
      have := card_sdiff_add_card_eq_card (monoStar sub v)
      have := deg v
      unfold T at hv
      rw [starDiff] at hv
      omega
    obtain ⟨e,he,ev⟩ : ∃ e ∈ N, v ∈ e := by
      rcases sideStar side v with h|h <;> rw [h] at hv
      · obtain ⟨e,he,hl⟩ := cl v hv
        exact ⟨e,he,(two (ns e he).1).mpr (Or.inl hl.symm)⟩
      · obtain ⟨e,he,hr⟩ := cr v hv
        exact ⟨e,he,(two (ns e he).1).mpr (Or.inr hr.symm)⟩
    have em : e ∈ M := mem_filter.mpr ⟨he,v,ev,z⟩
    have lt := card_lt_card ((ssubset_iff_of_subset s).mpr
      ⟨e,sm.mpr ⟨hn he,ev⟩,fun t => (mem_sdiff.mp (sm.mp t).1).2 (mem_union_right _ em)⟩)
    exact Nat.le_of_lt_succ (lt.trans_le (d v))
  exact (card_le_card s).trans (by omega)


-- Extend the three matchings until two vertices incident with at most
-- one colored edge each can only be adjacent along a colored edge.
omit [Fintype V] in
private lemma extend [Nonempty V] (F I : Finset (Sym2 V))
    (hi : ∀ v, (star I v).card ≤ 2) (deg : ∀ v, (star F v).card ≤ 5)
    (h : ∃ S, I ⊆ S ∧ S ⊆ F ∧ (∃ c, Legal S c) ∧ ∀ v, (star (F \ S) v).card ≤ 4) :
    ∃ S, I ⊆ S ∧ S ⊆ F ∧ (∃ c, Legal S c) ∧ (∀ v, (star (F \ S) v).card ≤ 4) ∧
      (∀ u v, s(u,v) ∈ F \ S → 3 ≤ (star S u).card + (star S v).card) ∧
      ∃ v, (star S v).card ≤ 2 := by
  obtain ⟨A,ia,af,ac,ad⟩ := h
  let P := F.powerset.filter fun S => A ⊆ S ∧ ∃ c, Legal S c
  obtain ⟨S,hs,opt⟩ := exists_max_image P Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr af,Subset.refl _,ac⟩⟩
  obtain ⟨sf,as',c,hc⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp sf
  have is' := ia.trans as'
  by_cases low : ∃ v, (star S v).card ≤ 2
  · refine ⟨S,is',sub,⟨c,hc⟩,fun v => ?_,?_,low⟩
    · exact (card_le_card (monoStar (sdiff_subset_sdiff (Subset.refl F) as') v)).trans (ad v)
    · intro u v he
      by_contra! bad
      obtain ⟨ef,ne⟩ := mem_sdiff.mp he
      have hnew := addEdge hc rfl ne bad
      have := opt (insert s(u,v) S) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset ef sub),as'.trans (subset_insert _ _),hnew⟩)
      rw [card_insert_of_notMem ne] at this
      omega
  -- If every vertex already meets three colored edges, release a crossing edge.
  push Not at low
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨e,he,ne⟩ := exists_mem_notMem_of_card_lt_card ((hi x).trans_lt (low x))
  have en : e ∉ I := fun t => ne (sm.mpr ⟨t,(sm.mp he).2⟩)
  have ie : I ⊆ S.erase e := fun f hf => mem_erase.mpr
    ⟨fun eq => en (eq ▸ hf), is' hf⟩
  have se := (erase_subset e S).trans sub
  have eq (v) : star (S.erase e) v = (star S v).erase e := by
    ext f
    simp only [sm,mem_erase,and_assoc]
  have lb (v) : 2 ≤ (star (S.erase e) v).card := by
    rw [eq]
    have := low v
    by_cases h : e ∈ star S v
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  refine ⟨S.erase e,ie,se,⟨c,fun f hf => hc.1 _ (mem_of_mem_erase hf),
    fun v => (hc.2 v).mono (show star (S.erase e) v ⊆ star S v from monoStar (erase_subset _ _) _)⟩,
    fun v => ?_,fun u v _ => ?_,x,?_⟩
  · rw [starDiff,card_sdiff_of_subset (monoStar se v)]
    have := deg v
    have := lb v
    omega
  · have := lb u
    have := lb v
    omega
  · have bound : (star S x).card ≤ 3 := by
      rw [← card_image_of_injOn (hc.2 x),← size3]
      apply card_le_card
      intro a ha
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      exact hc.1 f (sm.mp hf).1
    rw [eq,card_erase_of_mem he]
    omega

private def VC (G : SimpleGraph V) (S : Finset V) (c : V → Fin 8) :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

omit [Fintype V] in
private lemma greedy (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (L : V → Finset (Fin 8))
    (peel : ∀ T ⊆ D, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card < (L v).card) :
    ∃ c : V → Fin 8, VC G D c ∧ ∀ v ∈ D, c v ∈ L v := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    · obtain ⟨v,hv,b⟩ := peel D (Subset.refl _) hd
      obtain ⟨c,hc,cl⟩ := ih _ (erase_ssubset hv)
        (fun T s => peel _ (s.trans (erase_subset _ _)))
      obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card
        ((card_image_le (f := c)).trans_lt b)
      refine ⟨fun x => if x = v then i else c x,?_,?_⟩
      · intro x hx y hy adj
        dsimp only
        split_ifs with a b b
        · exact absurd (a.trans b.symm) adj.ne
        · subst x
          exact fun eq => ni (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,adj⟩,eq.symm⟩)
        · subst y
          exact fun eq => ni (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,adj.symm⟩,eq⟩)
        · exact hc x (mem_erase.mpr ⟨a,hx⟩) y (mem_erase.mpr ⟨b,hy⟩) adj
      · intro x hx
        dsimp only
        split
        · subst x; exact hi
        · exact cl x (mem_erase.mpr ⟨by assumption,hx⟩)
    · rw [not_nonempty_iff_eq_empty.mp hd]
      exact ⟨fun _ => 0,by simp [VC],by simp⟩

private lemma ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : ∀ v, G.degree v ≤ 5) (D : Finset V) (hd : D.Nonempty) :
    ∃ c : V → Fin 8, VC G Dᶜ c ∧ ∀ v ∈ Dᶜ, c v ∈ range3ᶜ := by
  apply greedy
  intro T sub ht
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hd
  obtain ⟨p⟩ := conn.preconnected x y
  obtain ⟨d,_,ha,hb⟩ := p.exists_boundary_dart (↑T : Set V) hx
    (fun h => mem_compl.mp (sub h) hy)
  refine ⟨d.toProd.1,ha,?_⟩
  have s : T.filter (G.Adj d.toProd.1) ⊂ G.neighborFinset d.toProd.1 := by
    apply (ssubset_iff_of_subset (fun e he => (mem_neighborFinset _ _ _).mpr
      (mem_filter.mp he).2)).mpr
    exact ⟨d.toProd.2,(mem_neighborFinset _ _ _).mpr d.adj,fun h => hb (mem_filter.mp h).1⟩
  rw [card_compl,Fintype.card_fin,size3]
  exact (card_lt_card s).trans_le ((G.card_neighborFinset_eq_degree _).le.trans (deg _))

omit [Fintype V] in
private lemma special (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V))
    (c : Sym2 V → Fin 8) (D : Finset V)
    (low : ∀ v ∈ D, (star S v).card ≤ 2)
    (pairs : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → s(u,v) ∈ S ∧ (star S u).card ≤ 1) :
    ∃ a : V → Fin 8, VC G D a ∧ ∀ v ∈ D, a v ∈ range3 \ (star S v).image c := by
  apply greedy
  intro T sub ht
  obtain ⟨v,hv⟩ := ht
  refine ⟨v,hv,?_⟩
  have b : (T.filter (G.Adj v)).card + (star S v).card < 3 := by
    by_cases h : (T.filter (G.Adj v)).Nonempty
    · obtain ⟨w,hw⟩ := h
      have z := (pairs v (sub hv) w (sub (mem_filter.mp hw).1) (mem_filter.mp hw).2).2
      have cmp : (T.filter (G.Adj v)).card ≤ (star S v).card := by
        apply card_le_card_of_injOn (fun u => s(v,u))
        · intro u hu
          obtain ⟨hu,had⟩ := mem_filter.mp hu
          exact sm.mpr ⟨(pairs v (sub hv) u (sub hu) had).1,Sym2.mem_mk_left _ _⟩
        · intro u _ w _ eq
          simp at eq
          exact eq.elim id (fun t => t.2.trans t.1)
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    have := low v (sub hv)
    omega
  have b1 : ((star S v).image c).card ≤ (star S v).card := card_image_le
  have b2 := card_sdiff_add_card_inter range3 ((star S v).image c)
  have b3 := card_le_card (inter_subset_right (s₁ := range3) (s₂ := (star S v).image c))
  rw [size3] at b2
  omega


private lemma vertices (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : ∀ v, G.degree v ≤ 5)
    (S : Finset (Sym2 V)) (sub : S ⊆ G.edgeFinset) {c : Sym2 V → Fin 8} (hc : Legal S c)
    (d4 : ∀ v, (star (G.edgeFinset \ S) v).card ≤ 4)
    (sat : ∀ u v, s(u,v) ∈ G.edgeFinset \ S → 3 ≤ (star S u).card + (star S v).card)
    (low : ∃ v, (star S v).card ≤ 2) :
    ∃ a : V → Fin 8, (∀ u v, G.Adj u v → a u ≠ a v) ∧
      (∀ v, ∀ e ∈ star S v, a v ≠ c e) ∧
      ∀ v, (star (G.edgeFinset \ S) v).card ≤ 3 + if a v ∈ range3 then 1 else 0 := by
  obtain ⟨D,hd,inc,bd,pairs⟩ : ∃ D : Finset V, D.Nonempty ∧
      (∀ v, (star S v).card ≤ 1 → v ∈ D) ∧ (∀ v ∈ D, (star S v).card ≤ 2) ∧
      (∀ u ∈ D, ∀ v ∈ D, G.Adj u v → s(u,v) ∈ S ∧ (star S u).card ≤ 1) := by
    by_cases h : ∃ v, (star S v).card ≤ 1
    · obtain ⟨w,hw⟩ := h
      refine ⟨univ.filter fun v => (star S v).card ≤ 1,⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩,
        fun v hv => mem_filter.mpr ⟨mem_univ _,hv⟩,
        fun v hv => (mem_filter.mp hv).2.trans (by decide),?_⟩
      intro u hu v hv adj
      have x := (mem_filter.mp hu).2
      have y := (mem_filter.mp hv).2
      refine ⟨?_,x⟩
      by_contra hn
      have := sat u v (mem_sdiff.mpr ⟨mem_edgeFinset.mpr adj,hn⟩)
      omega
    · obtain ⟨w,hw⟩ := low
      refine ⟨{w},singleton_nonempty _,fun v hv => (h ⟨v,hv⟩).elim,?_,?_⟩
      · intro v hv
        rwa [mem_singleton.mp hv]
      · intro u hu v hv adj
        exact absurd ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm) adj.ne
  obtain ⟨p,hp,lp⟩ := special G S c D bd pairs
  obtain ⟨q,hq,lq⟩ := ordinary G conn deg D hd
  let a := fun v => if v ∈ D then p v else q v
  have iffD (v) : a v ∈ range3 ↔ v ∈ D := by
    by_cases h : v ∈ D
    · simp [a,h,(mem_sdiff.mp (lp v h)).1]
    · simp [a,h,mem_compl.mp (lq v (mem_compl.mpr h))]
  refine ⟨a,?_,?_,?_⟩
  · intro u v adj eq
    have h : u ∈ D ↔ v ∈ D := by rw [← iffD,← iffD,eq]
    by_cases hu : u ∈ D
    · exact hp _ hu _ (h.mp hu) adj (by simpa only [a, if_pos hu, if_pos (h.mp hu)] using eq)
    · have hv := mt h.mpr hu
      exact hq _ (mem_compl.mpr hu) _ (mem_compl.mpr hv) adj
        (by simpa only [a, if_neg hu, if_neg hv] using eq)
  · intro v e he eq
    have hv := (iffD v).mp (eq.symm ▸ hc.1 e (sm.mp he).1)
    exact (mem_sdiff.mp (lp v hv)).2 (mem_image.mpr ⟨e,he,by
      simpa only [a, if_pos hv] using eq.symm⟩)
  · intro v
    split
    · exact d4 v
    · rename_i h
      have h2 := mt (inc v) (mt (iffD v).mpr h)
      rw [starDiff,card_sdiff_of_subset (monoStar sub v),starDeg]
      have := deg v
      omega

private def free (i j : Fin 8) := (range3ᶜ.erase i).erase j

private lemma freeSize (i j : Fin 8) :
    3 + (if i ∈ range3 then 1 else 0) + (if j ∈ range3 then 1 else 0) ≤ (free i j).card := by
  have step (A : Finset (Fin 8)) (h : A ⊆ range3ᶜ) (x : Fin 8) :
      A.card + (if x ∈ range3 then 1 else 0) ≤ (A.erase x).card + 1 := by
    by_cases hx : x ∈ A
    · rw [card_erase_of_mem hx, if_neg (mem_compl.mp (h hx))]
      omega
    rw [erase_eq_of_notMem hx]
    split <;> omega
  have := step range3ᶜ (Subset.refl _) i
  have := step _ (erase_subset i range3ᶜ) j
  have sz : range3ᶜ.card = 5 := by rw [card_compl,Fintype.card_fin,size3]
  unfold free
  omega

private lemma rest (S : Finset (Sym2 V)) {b : V → Bool} {l r : Sym2 V → V}
    (side : Sides S b l r) (a : V → Fin 8)
    (deg : ∀ v, (star S v).card ≤ 3 + if a v ∈ range3 then 1 else 0) :
    ∃ c : Sym2 V → Fin 8, (∀ v, Set.InjOn c ↑(star S v)) ∧
      ∀ v, ∀ e ∈ star S v, c e ∉ range3 ∧ a v ≠ c e := by
  let w (v) := if a v ∈ range3 then 1 else 0
  obtain ⟨c,cl,cr,hc⟩ := finishLists S l r w (by intro v; unfold w; split <;> decide)
    (fun v => (card_le_card (sideSub side v).1).trans (deg v))
    (fun v => (card_le_card (sideSub side v).2).trans (deg v))
    (fun e => free (a (l e)) (a (r e))) (fun _ _ => freeSize _ _)
  refine ⟨c,?_,?_⟩
  · intro v
    rcases sideStar side v with h|h <;> rw [h] <;> intro e he f hf eq
    · exact cl _ (fm.mp he).1 _ (fm.mp hf).1 ((fm.mp he).2.trans (fm.mp hf).2.symm) eq
    · exact cr _ (fm.mp he).1 _ (fm.mp hf).1 ((fm.mp he).2.trans (fm.mp hf).2.symm) eq
  · intro v e he
    obtain ⟨hs,hv⟩ := sm.mp he
    obtain ⟨hr,t⟩ := mem_erase.mp (hc e hs)
    obtain ⟨hl,z⟩ := mem_erase.mp t
    refine ⟨mem_compl.mp z,?_⟩
    rcases (two (side e hs).1).mp hv with rfl|rfl
    · exact hl.symm
    · exact hr.symm


private lemma total (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : ∀ v, G.degree v ≤ 5) :
    ∃ color : V ⊕ G.edgeSet → Fin 8, OMA.S_arxiv_2507_12737.IsTotalColoring G color := by
  have : Nonempty V := conn.nonempty
  obtain ⟨b,I,sub,hi,cutEdges⟩ := cut G deg
  choose! l r orient using cutEdges
  have side : Sides (G.edgeFinset \ I) b l r := orient
  have bound (v) : (star G.edgeFinset v).card ≤ 5 := by rw [starDeg]; exact deg v
  obtain ⟨S,isub,sf,⟨c,hc⟩,d4,sat,low⟩ :=
    extend _ _ hi bound (start _ _ hi bound sub side)
  obtain ⟨a,va,ac,ds⟩ := vertices G conn deg S sf hc d4 sat low
  have sides : Sides (G.edgeFinset \ S) b l r :=
    fun e he => side e (sdiff_subset_sdiff (Subset.refl _) isub he)
  obtain ⟨d,hd,ad⟩ := rest _ sides a ds
  let k := fun e => if e ∈ S then c e else d e
  have part (v) (e : G.edgeSet) (h : v ∈ e.val) (ne : e.val ∉ S) :
      e.val ∈ star (G.edgeFinset \ S) v :=
    sm.mpr ⟨mem_sdiff.mpr ⟨mem_edgeFinset.mpr e.property,ne⟩,h⟩
  refine ⟨Sum.elim a (fun e => k e.val),va,?_,?_⟩
  · intro e f ne shared eq
    obtain ⟨v,he,hf⟩ := shared
    change k e.val = k f.val at eq
    unfold k at eq
    split_ifs at eq with x y y
    · exact ne (Subtype.ext (hc.2 v (sm.mpr ⟨x,he⟩) (sm.mpr ⟨y,hf⟩) eq))
    · exact (ad v _ (part v f hf y)).1 (eq ▸ hc.1 _ x)
    · exact (ad v _ (part v e he x)).1 (eq.symm ▸ hc.1 _ y)
    · exact ne (Subtype.ext (hd v (part v e he x) (part v f hf y) eq))
  · intro v e he
    change a v ≠ k e.val
    unfold k
    split
    · exact ac _ _ (sm.mpr ⟨by assumption,he⟩)
    · exact (ad _ _ (part v e he (by assumption))).2

end Eight
end

theorem OMA.solution : OMA.R_arxiv_2507_12737_R1.H2 := by
  intro n G _ conn _ h _ _
  exact Eight.total G conn fun v => (G.degree_le_maxDegree v).trans h

