import OMAStatements.S_oeis_a322599_c2
import Mathlib

/-!
Proof of `oeis-a322599-c2`.

1. A graded lattice of rank 3 with 4 coatoms is described by its pattern `m`: `m S` is the number of atoms
   that lie below exactly the coatoms in `S`. The patterns that occur are the `Valid` ones
   (`exists_pattern`, `has_surj`), and two lattices are isomorphic exactly when their patterns differ by a
   permutation of the 4 coatoms (`iso_of_act`, `act_of_iso`). So `a n` is a number of orbits (`a_eq`).
2. Burnside's lemma reduces this to the patterns fixed by one permutation of each of the five cycle types
   (`burnside`). Such a pattern is a family of at most 6 sets of size at least 2 that pairwise share at most
   one coatom, one of 97 (`fams`), and a free choice of further atoms below one coatom only (`fiber_card`).
3. This gives the five generating functions (`cnt_series`, `lon0` to `lon4`) and their sum (`orb_series`).

Kohonen (arXiv 1804.03679) counts the lattices in this way, and AmfixXx (issue 208069) writes out the five
numerators.
-/

namespace OMA.P_oeis_a322599_c2

private abbrev Fam := Finset (Fin 4) → ℕ

/-- The conditions on the numbers `m S` of atoms that lie below exactly the coatoms in `S`. -/
private def Valid (m : Fam) : Prop :=
  (∀ S T, S ≠ T → 2 ≤ (S ∩ T).card → m S = 0 ∨ m T = 0) ∧ (∀ S, 2 ≤ S.card → m S ≤ 1) ∧
    m ∅ = 0 ∧ ∀ i, ∃ S, i ∈ S ∧ m S ≠ 0

/-- The points of the lattice with pattern `m`: bottom, top, coatoms, atoms. -/
private abbrev T (m : Fam) := Bool ⊕ (Fin 4 ⊕ (Σ S, Fin (m S)))

private def tle {m : Fam} : T m → T m → Prop
  | Sum.inl false, _ => True
  | _, Sum.inl true => True
  | Sum.inl true, _ => False
  | _, Sum.inl false => False
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => i = j
  | Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) => p = q
  | Sum.inr (Sum.inr p), Sum.inr (Sum.inl i) => i ∈ p.1
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False

private lemma tle_refl {m : Fam} (x : T m) : tle x x := by
  rcases x with (_ | _) | (i | p) <;> simp [tle]

private lemma tle_bot {m : Fam} (x : T m) : tle (Sum.inl false) x := by
  rcases x with (_ | _) | (i | p) <;> simp [tle]

private lemma tle_top {m : Fam} (x : T m) : tle x (Sum.inl true) := by
  rcases x with (_ | _) | (i | p) <;> simp [tle]

private lemma tle_trans {m : Fam} {x y z : T m} (h : tle x y) (h' : tle y z) : tle x z := by
  rcases x with (_ | _) | (i | p) <;> rcases y with (_ | _) | (j | q) <;>
    rcases z with (_ | _) | (k | r) <;> simp_all [tle]

private lemma tle_antisymm {m : Fam} {x y : T m} (h : tle x y) (h' : tle y x) : x = y := by
  rcases x with (_ | _) | (i | p) <;> rcases y with (_ | _) | (j | q) <;> simp_all [tle]

private lemma uniq {m : Fam} (hv : Valid m) {p q : Σ S, Fin (m S)} {i j : Fin 4}
    (h1 : i ∈ p.1) (h2 : j ∈ p.1) (h3 : i ∈ q.1) (h4 : j ∈ q.1) : p = q ∨ i = j := by
  by_contra hc
  push Not at hc
  obtain ⟨hpq, hij⟩ := hc
  obtain ⟨S, k⟩ := p
  obtain ⟨S', l⟩ := q
  have hk := k.2
  have hl := l.2
  by_cases hS : S = S'
  · subst hS
    have h : 2 ≤ S.card := by
      have : ({i, j} : Finset (Fin 4)) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simpa [Finset.card_pair hij] using Finset.card_le_card this
    have := hv.2.1 S h
    apply hpq
    congr 1
    ext; omega
  · have h : 2 ≤ (S ∩ S').card := by
      have : ({i, j} : Finset (Fin 4)) ⊆ S ∩ S' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [*]
      simpa [Finset.card_pair hij] using Finset.card_le_card this
    rcases hv.1 S S' hS h with h | h <;> omega

private lemma tlub {m : Fam} (hv : Valid m) (x y : T m) :
    ∃ z, tle x z ∧ tle y z ∧ ∀ w, tle x w → tle y w → tle z w := by
  by_cases hxy : tle x y
  · exact ⟨y, hxy, tle_refl y, fun w _ h => h⟩
  by_cases hyx : tle y x
  · exact ⟨x, tle_refl x, hyx, fun w h _ => h⟩
  by_cases hc : ∃ i p q, x = Sum.inr (Sum.inr p) ∧ y = Sum.inr (Sum.inr q) ∧ i ∈ p.1 ∧ i ∈ q.1
  · obtain ⟨i, p, q, rfl, rfl, h1, h2⟩ := hc
    refine ⟨Sum.inr (Sum.inl i), h1, h2, ?_⟩
    have hpq : p ≠ q := hxy
    rintro ((_ | _) | (j | r)) h h'
    · exact h
    · trivial
    · exact (uniq hv h1 h h2 h').resolve_left hpq
    · exact absurd ((show p = r from h).trans (show q = r from h').symm) hpq
  · refine ⟨Sum.inl true, tle_top _, tle_top _, ?_⟩
    rintro ((_ | _) | (j | r)) h h' <;>
    rcases x with (_ | _) | (i | p) <;> rcases y with (_ | _) | (k | q) <;>
      simp_all [tle]

private lemma tglb {m : Fam} (hv : Valid m) (x y : T m) :
    ∃ z, tle z x ∧ tle z y ∧ ∀ w, tle w x → tle w y → tle w z := by
  by_cases hxy : tle x y
  · exact ⟨x, tle_refl x, hxy, fun w h _ => h⟩
  by_cases hyx : tle y x
  · exact ⟨y, hyx, tle_refl y, fun w _ h => h⟩
  by_cases hc : ∃ (p : Σ S, Fin (m S)) (i j : Fin 4), x = Sum.inr (Sum.inl i) ∧ y = Sum.inr (Sum.inl j) ∧ i ∈ p.1 ∧ j ∈ p.1
  · obtain ⟨p, i, j, rfl, rfl, h1, h2⟩ := hc
    refine ⟨Sum.inr (Sum.inr p), h1, h2, ?_⟩
    have hij : i ≠ j := hxy
    rintro ((_ | _) | (k | r)) h h'
    · trivial
    · exact h
    · exact absurd ((show k = i from h).symm.trans (show k = j from h')) hij
    · exact (uniq hv h h' h1 h2).resolve_right hij
  · refine ⟨Sum.inl false, tle_bot _, tle_bot _, ?_⟩
    rintro ((_ | _) | (j | r)) h h' <;>
    rcases x with (_ | _) | (i | p) <;> rcases y with (_ | _) | (k | q) <;>
      first
        | (simp_all [tle]; done)
        | exact absurd ⟨r, i, k, rfl, rfl, h, h'⟩ hc

section
variable {α : Type} [Lattice α] [BoundedOrder α]

/-- `e` identifies the lattice with the pattern `m`. -/
private def Is (m : Fam) (e : α ≃ T m) : Prop := ∀ x y, x ≤ y ↔ tle (e x) (e y)

private lemma is_bot {m : Fam} {e : α ≃ T m} (he : Is m e) : e ⊥ = Sum.inl false := by
  refine tle_antisymm ?_ (tle_bot _)
  have := (he ⊥ (e.symm (Sum.inl false))).1 bot_le
  rwa [e.apply_symm_apply] at this

private lemma is_top {m : Fam} {e : α ≃ T m} (he : Is m e) : e ⊤ = Sum.inl true := by
  refine tle_antisymm (tle_top _) ?_
  have := (he (e.symm (Sum.inl true)) ⊤).1 le_top
  rwa [e.apply_symm_apply] at this

private lemma is_atom {m : Fam} (hv : Valid m) {e : α ≃ T m} (he : Is m e) (x : α) :
    IsAtom x ↔ ∃ p, e x = Sum.inr (Sum.inr p) := by
  constructor
  · intro hx
    have hne : e x ≠ Sum.inl false := fun h => hx.1 (e.injective (h.trans (is_bot he).symm))
    -- below every coatom there is an atom
    have low : ∀ p, tle (Sum.inr (Sum.inr p)) (e x) → e x = Sum.inr (Sum.inr p) := by
      intro p hp
      have h1 : e.symm (Sum.inr (Sum.inr p)) ≤ x := by rw [he, e.apply_symm_apply]; exact hp
      rcases hx.le_iff.1 h1 with h | h
      · have := congrArg e h
        rw [e.apply_symm_apply, is_bot he] at this
        exact absurd this (by simp)
      · rw [← h, e.apply_symm_apply]
    have ex : ∀ i : Fin 4, ∃ p : Σ S, Fin (m S), i ∈ p.1 := by
      intro i
      obtain ⟨S, hS, h0⟩ := hv.2.2.2 i
      exact ⟨⟨S, ⟨0, Nat.pos_of_ne_zero h0⟩⟩, hS⟩
    rcases hq : e x with (_ | _) | (i | p)
    · exact absurd hq hne
    · obtain ⟨p, _⟩ := ex 0
      have := low p (by rw [hq]; exact tle_top _)
      rw [hq] at this; exact absurd this (by simp)
    · obtain ⟨p, hp⟩ := ex i
      have := low p (by rw [hq]; exact hp)
      rw [hq] at this; exact absurd this (by simp)
    · exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    refine ⟨fun h => ?_, fun y hy => ?_⟩
    · rw [h, is_bot he] at hp; exact absurd hp (by simp)
    · have h1 := (he y x).1 hy.le
      have h2 : e y ≠ e x := fun h => hy.ne (e.injective h)
      apply e.injective
      rw [is_bot he]
      rw [hp] at h1 h2
      rcases h : e y with (_ | _) | (i | q) <;> rw [h] at h1 h2 <;> simp_all [tle]

private lemma is_coatom {m : Fam} (hv : Valid m) {e : α ≃ T m} (he : Is m e) (x : α) :
    IsCoatom x ↔ ∃ i, e x = Sum.inr (Sum.inl i) := by
  constructor
  · intro hx
    have hne : e x ≠ Sum.inl true := fun h => hx.1 (e.injective (h.trans (is_top he).symm))
    have low : ∀ i, tle (e x) (Sum.inr (Sum.inl i)) → e x = Sum.inr (Sum.inl i) := by
      intro p hp
      have h1 : x ≤ e.symm (Sum.inr (Sum.inl p)) := by rw [he, e.apply_symm_apply]; exact hp
      rcases hx.le_iff.1 h1 with h | h
      · have := congrArg e h
        rw [e.apply_symm_apply, is_top he] at this
        exact absurd this (by simp)
      · rw [← h, e.apply_symm_apply]
    rcases hq : e x with (_ | _) | (i | p)
    · have := low 0 (by rw [hq]; exact tle_bot _)
      rw [hq] at this; exact absurd this (by simp)
    · exact absurd hq hne
    · exact ⟨i, rfl⟩
    · have hS : p.1.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have h1 := p.2.2
        have h2 : m p.1 = 0 := by rw [h0]; exact hv.2.2.1
        omega
      obtain ⟨i, hi⟩ := hS
      have := low i (by rw [hq]; exact hi)
      rw [hq] at this; exact absurd this (by simp)
  · rintro ⟨p, hp⟩
    refine ⟨fun h => ?_, fun y hy => ?_⟩
    · rw [h, is_top he] at hp; exact absurd hp (by simp)
    · have h1 := (he x y).1 hy.le
      have h2 : e x ≠ e y := fun h => hy.ne (e.injective h)
      apply e.injective
      rw [is_top he]
      rw [hp] at h1 h2
      rcases h : e y with (_ | _) | (i | q) <;> rw [h] at h1 h2 <;> simp_all [tle]

private lemma is_card_atom {m : Fam} (hv : Valid m) {e : α ≃ T m} (he : Is m e) :
    {x : α | IsAtom x}.ncard = ∑ S, m S := by
  have h : {x : α | IsAtom x} = Set.range fun p => e.symm (Sum.inr (Sum.inr p)) := by
    ext x
    rw [Set.mem_setOf_eq, is_atom hv he, Set.mem_range]
    exact exists_congr fun p => by rw [Equiv.symm_apply_eq]; exact eq_comm
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ (fun p q h => by simpa using h),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

private lemma is_card_coatom {m : Fam} (hv : Valid m) {e : α ≃ T m} (he : Is m e) :
    {x : α | IsCoatom x}.ncard = 4 := by
  have h : {x : α | IsCoatom x} = Set.range fun p => e.symm (Sum.inr (Sum.inl p)) := by
    ext x
    rw [Set.mem_setOf_eq, is_coatom hv he, Set.mem_range]
    exact exists_congr fun p => by rw [Equiv.symm_apply_eq]; exact eq_comm
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ (fun p q h => by simpa using h),
    Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

private lemma flag_mem (s : Flag α) (x : α) (h : ∀ y ∈ s, x ≤ y ∨ y ≤ x) : x ∈ s := by
  rw [Flag.mem_iff_forall_le_or_ge]
  intro y hy
  exact h y hy

private lemma is_flag {m : Fam} (hv : Valid m) {e : α ≃ T m} (he : Is m e) (s : Flag α) :
    (s : Set α).ncard = 4 := by
  classical
  have hbot : (⊥ : α) ∈ s := flag_mem s _ fun y _ => Or.inl bot_le
  have htop : (⊤ : α) ∈ s := flag_mem s _ fun y _ => Or.inr le_top
  have hch : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x := fun x hx y hy => s.le_or_le hx hy
  have hco : ∃ i, e.symm (Sum.inr (Sum.inl i)) ∈ s := by
    by_contra hno
    push Not at hno
    by_cases hat : ∃ p, e.symm (Sum.inr (Sum.inr p)) ∈ s
    · obtain ⟨p, hp⟩ := hat
      have hS : p.1.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have h1 := p.2.2
        have h2 : m p.1 = 0 := by rw [h0]; exact hv.2.2.1
        omega
      obtain ⟨i, hi⟩ := hS
      refine hno i (flag_mem s _ fun y hy => ?_)
      rw [he, he, e.apply_symm_apply]
      have h := hch _ hp y hy
      rw [he, he, e.apply_symm_apply] at h
      have h' := hno
      rcases hq : e y with (_ | _) | (j | q)
      · exact Or.inr (tle_bot _)
      · exact Or.inl (tle_top _)
      · exact absurd (by rw [← hq, e.symm_apply_apply]; exact hy) (hno j)
      · rw [hq] at h
        have : p = q := by rcases h with h | h; exact h; exact h.symm
        subst this; exact Or.inr hi
    · push Not at hat
      refine hno 0 (flag_mem s _ fun y hy => ?_)
      rw [he, he, e.apply_symm_apply]
      rcases hq : e y with (_ | _) | (j | q)
      · exact Or.inr (tle_bot _)
      · exact Or.inl (tle_top _)
      · exact absurd (by rw [← hq, e.symm_apply_apply]; exact hy) (hno j)
      · exact absurd (by rw [← hq, e.symm_apply_apply]; exact hy) (hat q)
  obtain ⟨i, hi⟩ := hco
  have hat : ∃ p, e.symm (Sum.inr (Sum.inr p)) ∈ s := by
    by_contra hat
    push Not at hat
    obtain ⟨S, hS, h0⟩ := hv.2.2.2 i
    refine hat ⟨S, ⟨0, Nat.pos_of_ne_zero h0⟩⟩ (flag_mem s _ fun y hy => ?_)
    have h := hch _ hi y hy
    rw [he, he, e.apply_symm_apply] at h ⊢
    rcases hq : e y with (_ | _) | (j | q)
    · exact Or.inr (tle_bot _)
    · exact Or.inl (tle_top _)
    · rw [hq] at h
      have : i = j := by rcases h with h | h; exact h; exact h.symm
      subst this; exact Or.inl hS
    · exact absurd (by rw [← hq, e.symm_apply_apply]; exact hy) (hat q)
  obtain ⟨p, hp⟩ := hat
  have hs : (s : Set α) = ((Finset.univ.image fun k : Fin 4 =>
      e.symm (![Sum.inl false, Sum.inl true, Sum.inr (Sum.inl i), Sum.inr (Sum.inr p)] k)) :
        Finset α) := by
    ext y
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, SetLike.mem_coe]
    constructor
    · intro hy
      have h1 := hch _ hi y hy
      have h2 := hch _ hp y hy
      rw [he, he, e.apply_symm_apply] at h1 h2
      rcases hq : e y with (_ | _) | (j | q)
      · exact ⟨0, by rw [Equiv.symm_apply_eq, hq]; rfl⟩
      · exact ⟨1, by rw [Equiv.symm_apply_eq, hq]; rfl⟩
      · rw [hq] at h1
        have : i = j := by rcases h1 with h | h; exact h; exact h.symm
        exact ⟨2, by rw [Equiv.symm_apply_eq, hq, this]; rfl⟩
      · rw [hq] at h2
        have : p = q := by rcases h2 with h | h; exact h; exact h.symm
        exact ⟨3, by rw [Equiv.symm_apply_eq, hq, this]; rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · have : e.symm (Sum.inl false) = ⊥ := by rw [Equiv.symm_apply_eq, is_bot he]
        show e.symm (Sum.inl false) ∈ s
        rw [this]; exact hbot
      · have : e.symm (Sum.inl true) = ⊤ := by rw [Equiv.symm_apply_eq, is_top he]
        show e.symm (Sum.inl true) ∈ s
        rw [this]; exact htop
      · exact hi
      · exact hp
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hab := e.symm.injective hab
    fin_cases a <;> fin_cases b <;> simp_all
end


section
variable {α : Type} [Finite α] [Lattice α] [BoundedOrder α]

private lemma no_five (h4 : ∀ s : Flag α, (s : Set α).ncard = 4) (f : Fin 5 → α)
    (hf : StrictMono f) : False := by
  obtain ⟨s, hs⟩ := (hf.monotone.isChain_range).exists_subset_flag
  have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [h4, ← Set.image_univ, Set.ncard_image_of_injective _ hf.injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

private lemma cls (h4 : ∀ s : Flag α, (s : Set α).ncard = 4) {x : α} (h0 : x ≠ ⊥) (h1 : x ≠ ⊤) :
    IsAtom x ∨ IsCoatom x := by
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  have ha' : ∃ w, w < x ∧ w ≠ ⊥ := by
    by_contra hn; push Not at hn; exact ha ⟨h0, hn⟩
  have hb' : ∃ w, x < w ∧ w ≠ ⊤ := by
    by_contra hn; push Not at hn; exact hb ⟨h1, hn⟩
  obtain ⟨w, hw, hw0⟩ := ha'
  obtain ⟨v, hv, hv0⟩ := hb'
  refine no_five h4 ![⊥, w, x, v, ⊤] ?_
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact bot_lt_iff_ne_bot.2 hw0
  · exact hw
  · exact hv
  · exact lt_top_iff_ne_top.2 hv0

private lemma fourth (h4 : ∀ s : Flag α, (s : Set α).ncard = 4) (x : α) :
    ∃ y, y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ≠ x ∧ (x ≤ y ∨ y ≤ x) := by
  classical
  obtain ⟨s, hs⟩ := (Set.subsingleton_singleton (a := x)).isChain (r := (· ≤ ·)) |>.exists_subset_flag
  have hx : x ∈ s := hs rfl
  by_contra hn
  push Not at hn
  have h1 : (s : Set α) ⊆ (({⊥, ⊤, x} : Finset α) : Set α) := by
    intro y hy
    by_contra hc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hc
    have := hn y hc.1 hc.2.1 hc.2.2
    rcases s.le_or_le hx hy with h | h
    · exact this.1 h
    · exact this.2 h
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [h4, Set.ncard_coe_finset] at h2
  have := Finset.card_le_three (a := (⊥ : α)) (b := ⊤) (c := x)
  omega

private lemma up (h4 : ∀ s : Flag α, (s : Set α).ncard = 4) {x : α} (hx : IsAtom x) :
    ¬ IsCoatom x ∧ ∃ c, IsCoatom c ∧ x ≤ c := by
  obtain ⟨y, h0, h1, h2, h3⟩ := fourth h4 x
  have hxy : x ≤ y := by
    rcases h3 with h | h
    · exact h
    · rcases hx.le_iff.1 h with h | h
      · exact absurd h h0
      · exact absurd h h2
  have hlt : x < y := lt_of_le_of_ne hxy (Ne.symm h2)
  refine ⟨fun hc => h1 (hc.2 y hlt), y, ?_, hxy⟩
  rcases cls h4 h0 h1 with h | h
  · exact absurd (h.2 x hlt) hx.1
  · exact h

private lemma down (h4 : ∀ s : Flag α, (s : Set α).ncard = 4) {x : α} (hx : IsCoatom x) :
    ∃ c, IsAtom c ∧ c ≤ x := by
  obtain ⟨y, h0, h1, h2, h3⟩ := fourth h4 x
  have hxy : y ≤ x := by
    rcases h3 with h | h
    · rcases hx.le_iff.1 h with h | h
      · exact absurd h h1
      · exact absurd h h2
    · exact h
  have hlt : y < x := lt_of_le_of_ne hxy h2
  refine ⟨y, ?_, hxy⟩
  rcases cls h4 h0 h1 with h | h
  · exact h
  · exact absurd (h.2 x hlt) hx.1

private lemma pair_false (h4 : ∀ s : Flag α, (s : Set α).ncard = 4) {x y c d : α} (hx : IsAtom x)
    (hy : IsAtom y) (hc : IsCoatom c) (hd : IsCoatom d) (hxy : x ≠ y) (hcd : c ≠ d)
    (h1 : x ≤ c) (h2 : x ≤ d) (h3 : y ≤ c) (h5 : y ≤ d) : False := by
  have hx' : x ≤ c ⊓ d := le_inf h1 h2
  have hy' : y ≤ c ⊓ d := le_inf h3 h5
  have hlt : c ⊓ d < c := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have h6 : c ≤ d := by rw [← h]; exact inf_le_right
    rcases hc.le_iff.1 h6 with h | h
    · exact hd.1 h
    · exact hcd h.symm
  have h0 : c ⊓ d ≠ ⊥ := fun h => hx.1 (le_bot_iff.1 (h ▸ hx'))
  have h7 : c ⊓ d ≠ ⊤ := fun h => hc.1 (top_le_iff.1 (by rw [← h]; exact inf_le_left))
  rcases cls h4 h0 h7 with h | h
  · rcases h.le_iff.1 hx' with e | e
    · exact hx.1 e
    · rcases h.le_iff.1 hy' with e' | e'
      · exact hy.1 e'
      · exact hxy (e.trans e'.symm)
  · exact hc.1 (h.2 c hlt)

private lemma exists_pattern (h4 : ∀ s : Flag α, (s : Set α).ncard = 4)
    (hc4 : {x : α | IsCoatom x}.ncard = 4) :
    ∃ m, Valid m ∧ ∃ e : α ≃ T m, Is m e := by
  classical
  have hσ : Nonempty (Fin 4 ≃ {x : α // IsCoatom x}) := by
    have : Nat.card {x : α // IsCoatom x} = 4 := hc4
    exact ⟨(Finite.equivFinOfCardEq this).symm⟩
  obtain ⟨σ⟩ := hσ
  let supp : {a : α // IsAtom a} → Finset (Fin 4) :=
    fun a => Finset.univ.filter fun i => a.1 ≤ (σ i).1
  have hsupp : ∀ a i, i ∈ supp a ↔ a.1 ≤ (σ i).1 := fun a i => by simp [supp]
  let m : Fam := fun S => Nat.card {a // supp a = S}
  let κ : (Σ S, Fin (m S)) ≃ {a : α // IsAtom a} :=
    (Equiv.sigmaCongrRight fun S => (Finite.equivFin {a // supp a = S}).symm).trans
      (Equiv.sigmaFiberEquiv supp)
  have hκ : ∀ p, supp (κ p) = p.1 := fun p => ((Finite.equivFin {a // supp a = p.1}).symm p.2).2
  have hσne : ∀ {i j}, i ≠ j → (σ i).1 ≠ (σ j).1 := fun h h' => h (σ.injective (Subtype.ext h'))
  have hpair : ∀ a b : {a : α // IsAtom a}, 2 ≤ (supp a ∩ supp b).card → a = b := by
    intro a b h
    by_contra hab
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
    rw [Finset.mem_inter, hsupp, hsupp] at hi hj
    exact pair_false h4 a.2 b.2 (σ i).2 (σ j).2 (fun h => hab (Subtype.ext h)) (hσne hij)
      hi.1 hj.1 hi.2 hj.2
  have hne : ∀ S, m S ≠ 0 → ∃ a, supp a = S := by
    intro S h
    obtain ⟨a⟩ := (Nat.card_ne_zero.1 h).1
    exact ⟨a.1, a.2⟩
  have hm : Valid m := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S S' hS h
      by_contra hc
      push Not at hc
      obtain ⟨a, rfl⟩ := hne S hc.1
      obtain ⟨b, rfl⟩ := hne S' hc.2
      exact hS (congrArg supp (hpair a b h))
    · intro S h
      have : Subsingleton {a // supp a = S} := by
        refine ⟨fun a b => Subtype.ext (hpair a.1 b.1 ?_)⟩
        rw [a.2, b.2, Finset.inter_self]; exact h
      exact Finite.card_le_one_iff_subsingleton.2 this
    · by_contra h
      obtain ⟨a, ha⟩ := hne _ h
      obtain ⟨c, hc, hac⟩ := (up h4 a.2).2
      have : σ.symm ⟨c, hc⟩ ∈ supp a := by rw [hsupp, σ.apply_symm_apply]; exact hac
      rw [ha] at this
      simp at this
    · intro i
      obtain ⟨a, ha, hai⟩ := down h4 (σ i).2
      refine ⟨supp ⟨a, ha⟩, (hsupp _ _).2 hai, ?_⟩
      exact Nat.card_ne_zero.2 ⟨⟨⟨⟨a, ha⟩, rfl⟩⟩, inferInstance⟩
  let f : T m → α
    | Sum.inl false => ⊥
    | Sum.inl true => ⊤
    | Sum.inr (Sum.inl i) => (σ i).1
    | Sum.inr (Sum.inr p) => (κ p).1
  have hle : ∀ u v, f u ≤ f v ↔ tle u v := by
    have hbt : (⊥ : α) ≠ ⊤ := by
      intro h
      obtain ⟨y, h0, h1, _⟩ := fourth h4 (⊥ : α)
      exact h0 (le_bot_iff.1 (by rw [h]; exact le_top))
    rintro ((_ | _) | (i | p)) ((_ | _) | (j | q))
    · exact ⟨fun _ => trivial, fun _ => le_rfl⟩
    · exact ⟨fun _ => trivial, fun _ => bot_le⟩
    · exact ⟨fun _ => trivial, fun _ => bot_le⟩
    · exact ⟨fun _ => trivial, fun _ => bot_le⟩
    · exact ⟨fun h => hbt (top_le_iff.1 h), fun h => absurd h (by simp [tle])⟩
    · exact ⟨fun _ => trivial, fun _ => le_rfl⟩
    · exact ⟨fun h => (σ j).2.1 (top_le_iff.1 h), fun h => absurd h (by simp [tle])⟩
    · refine ⟨fun h => ?_, fun h => absurd h (by simp [tle])⟩
      have h : (⊤ : α) ≤ (κ q).1 := h
      obtain ⟨c, hc, hle⟩ := (up h4 (κ q).2).2
      exact absurd (top_le_iff.1 (h.trans hle)) hc.1
    · refine ⟨fun h => ?_, fun h => absurd h (by simp [tle])⟩
      have h : (σ i).1 ≤ (⊥ : α) := h
      obtain ⟨c, hc, hle⟩ := down h4 (σ i).2
      exact absurd (le_bot_iff.1 (hle.trans h)) hc.1
    · exact ⟨fun _ => trivial, fun _ => le_top⟩
    · constructor
      · intro h
        rcases (σ i).2.le_iff.1 h with h | h
        · exact absurd h (σ j).2.1
        · exact (σ.injective (Subtype.ext h)).symm
      · intro h
        have h : i = j := h
        rw [h]
    · constructor
      · intro h
        have h : (σ i).1 ≤ (κ q).1 := h
        rcases (σ i).2.le_iff.1 h with e | e
        · obtain ⟨c, hc, hle⟩ := (up h4 (κ q).2).2
          rw [e] at hle
          exact absurd (top_le_iff.1 hle) hc.1
        · exact absurd (e ▸ (σ i).2) (up h4 (κ q).2).1
      · intro h; exact absurd h (by simp [tle])
    · exact ⟨fun h => (κ p).2.1 (le_bot_iff.1 h), fun h => absurd h (by simp [tle])⟩
    · exact ⟨fun _ => trivial, fun _ => le_top⟩
    · rw [show tle (Sum.inr (Sum.inr p) : T m) (Sum.inr (Sum.inl j)) ↔ j ∈ p.1 from Iff.rfl,
        ← hκ p, hsupp]
    · constructor
      · intro h
        rcases (κ q).2.le_iff.1 h with h | h
        · exact absurd h (κ p).2.1
        · exact κ.injective (Subtype.ext h)
      · intro h
        have h : p = q := h
        rw [h]
  have hinj : Function.Injective f := fun u v h =>
    tle_antisymm ((hle u v).1 h.le) ((hle v u).1 h.ge)
  have hsur : Function.Surjective f := by
    intro x
    by_cases h0 : x = ⊥
    · exact ⟨Sum.inl false, h0.symm⟩
    by_cases h1 : x = ⊤
    · exact ⟨Sum.inl true, h1.symm⟩
    rcases cls h4 h0 h1 with h | h
    · exact ⟨Sum.inr (Sum.inr (κ.symm ⟨x, h⟩)), congrArg Subtype.val (κ.apply_symm_apply ⟨x, h⟩)⟩
    · exact ⟨Sum.inr (Sum.inl (σ.symm ⟨x, h⟩)), congrArg Subtype.val (σ.apply_symm_apply ⟨x, h⟩)⟩
  refine ⟨m, hm, (Equiv.ofBijective f ⟨hinj, hsur⟩).symm, fun x y => ?_⟩
  rw [← hle]
  have hf : ∀ x, f ((Equiv.ofBijective f ⟨hinj, hsur⟩).symm x) = x :=
    (Equiv.ofBijective f ⟨hinj, hsur⟩).apply_symm_apply
  rw [hf, hf]
end

/-- Relabeling of the coatoms. -/
private def act (g : Equiv.Perm (Fin 4)) (m : Fam) : Fam := fun S => m (S.map g.symm.toEmbedding)

private lemma map_symm_map (g : Equiv.Perm (Fin 4)) (S : Finset (Fin 4)) :
    (S.map g.toEmbedding).map g.symm.toEmbedding = S := by
  ext i; simp

private lemma iso_of_act (g : Equiv.Perm (Fin 4)) (m : Fam) :
    ∃ ε : T m ≃ T (act g m), ∀ u v, tle u v ↔ tle (ε u) (ε v) := by
  let κ : (Σ S, Fin (m S)) ≃ (Σ S, Fin (act g m S)) :=
    Equiv.sigmaCongr (Equiv.finsetCongr g)
      (fun S => finCongr (show m S = m ((S.map g.toEmbedding).map g.symm.toEmbedding) by
        rw [map_symm_map]))
  have hκ : ∀ p, (κ p).1 = p.1.map g.toEmbedding := fun p => rfl
  refine ⟨Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr g κ), ?_⟩
  rintro ((_ | _) | (i | p)) ((_ | _) | (j | q))
  all_goals try exact Iff.rfl
  · exact g.injective.eq_iff.symm
  · show j ∈ p.1 ↔ g j ∈ (κ p).1
    rw [hκ]; simp
  · exact κ.injective.eq_iff.symm

section
variable {α : Type} [Finite α] [Lattice α] [BoundedOrder α]

private lemma pattern_count {m : Fam} (hv : Valid m) {e : α ≃ T m} (he : Is m e)
    (S : Finset (Fin 4)) :
    m S = {x : α | IsAtom x ∧ ∀ i, i ∈ S ↔ x ≤ e.symm (Sum.inr (Sum.inl i))}.ncard := by
  have h : {x : α | IsAtom x ∧ ∀ i, i ∈ S ↔ x ≤ e.symm (Sum.inr (Sum.inl i))} =
      Set.range fun k : Fin (m S) => e.symm (Sum.inr (Sum.inr ⟨S, k⟩)) := by
    ext x
    rw [Set.mem_setOf_eq, is_atom hv he, Set.mem_range]
    constructor
    · rintro ⟨⟨⟨S', k⟩, hp⟩, h⟩
      have : S = S' := by
        ext i
        rw [h, he, hp, e.apply_symm_apply]; exact Iff.rfl
      subst this
      exact ⟨k, by rw [Equiv.symm_apply_eq, hp]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨⟨S, k⟩, e.apply_symm_apply _⟩, fun i => ?_⟩
      rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact Iff.rfl
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ (fun p q h => by simpa using h),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma act_of_iso {m m' : Fam} (hv : Valid m) (hv' : Valid m') {e : α ≃ T m} {e' : α ≃ T m'}
    (he : Is m e) (he' : Is m' e') : ∃ g, m' = act g m := by
  have h1 : ∀ i, ∃ j, e' (e.symm (Sum.inr (Sum.inl i))) = Sum.inr (Sum.inl j) := fun i =>
    (is_coatom hv' he' _).1 ((is_coatom hv he _).2 ⟨i, e.apply_symm_apply _⟩)
  choose g hg using h1
  have hinj : Function.Injective g := by
    intro i j h
    have := (hg i).trans ((congrArg (fun k => (Sum.inr (Sum.inl k) : T m')) h).trans (hg j).symm)
    simpa using this
  let γ : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
  refine ⟨γ, funext fun S => ?_⟩
  unfold act
  rw [pattern_count hv he, pattern_count hv' he']
  congr 1
  ext x
  refine and_congr_right fun _ => ?_
  rw [← γ.forall_congr_right]
  refine forall_congr' fun i => ?_
  have h2 : e'.symm (Sum.inr (Sum.inl (γ i))) = e.symm (Sum.inr (Sum.inl i)) := by
    rw [Equiv.symm_apply_eq]; exact (hg i).symm
  rw [h2]
  refine iff_congr ?_ Iff.rfl
  constructor
  · intro h; exact Finset.mem_map.2 ⟨γ i, h, by simp⟩
  · intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
    have : j = γ i := by rw [← hji]; simp
    rwa [← this]
end

private abbrev B4 := Finset (Fin 4)

/-- The sets with at least two elements. -/
private def bigs : List B4 :=
  [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
    {0, 1, 2, 3}]

/-- The sublists whose members share at most one element pairwise. -/
private def fams : List B4 → List (List B4)
  | [] => [[]]
  | S :: L => fams L ++ ((fams L).filter fun F => ∀ T ∈ F, (S ∩ T).card ≤ 1).map (S :: ·)

private lemma mem_bigs (S : B4) : S ∈ bigs ↔ 2 ≤ S.card := by revert S; decide +kernel

/-- The coatoms that lie over no atom of the family. -/
private def Un (F : List B4) : B4 := Finset.univ.filter fun i => ∀ S ∈ F, i ∉ S

private def wt (F : List B4) : ℕ := F.length + (Un F).card

private def Finv (g : Equiv.Perm (Fin 4)) (F : List B4) : Prop :=
  ∀ S : B4, S ∈ F ↔ S.map g.toEmbedding ∈ F

private instance (g : Equiv.Perm (Fin 4)) (F : List B4) : Decidable (Finv g F) := by
  unfold Finv; infer_instance

private def fam : Finset (List B4) := (fams bigs).toFinset

private lemma fams_mem (p : B4 → Prop) [DecidablePred p] (L : List B4) (hL : L.Nodup)
    (h : ∀ S ∈ L, ∀ T ∈ L, p S → p T → S ≠ T → (S ∩ T).card ≤ 1) :
    L.filter p ∈ fams L := by
  induction L with
  | nil => simp [fams]
  | cons S L ih =>
    have h1 := ih (List.nodup_cons.1 hL).2 fun A hA B hB =>
      h A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB)
    unfold fams
    rw [List.mem_append]
    by_cases hS : p S
    · right
      rw [List.filter_cons_of_pos (by simpa using hS), List.mem_map]
      refine ⟨_, List.mem_filter.2 ⟨h1, ?_⟩, rfl⟩
      rw [decide_eq_true_eq]
      intro T hT
      obtain ⟨hT1, hT2⟩ := List.mem_filter.1 hT
      refine h S List.mem_cons_self T (List.mem_cons_of_mem _ hT1) hS (by simpa using hT2) ?_
      rintro rfl
      exact (List.nodup_cons.1 hL).1 hT1
    · left
      rw [List.filter_cons_of_neg (by simpa using hS)]
      exact h1

private lemma fam_spec : ∀ F ∈ fam, bigs.filter (fun S => S ∈ F) = F ∧ F.Nodup ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) ∧ (∀ S ∈ F, 2 ≤ S.card) := by
  have h : ∀ F ∈ fams bigs, bigs.filter (fun S => S ∈ F) = F ∧ F.Nodup ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) ∧ (∀ S ∈ F, 2 ≤ S.card) := by decide +kernel
  exact fun F hF => h F (List.mem_toFinset.1 hF)

private def Lm (m : Fam) : List B4 := bigs.filter fun S => m S ≠ 0

private lemma mem_Lm (m : Fam) (S : B4) : S ∈ Lm m ↔ 2 ≤ S.card ∧ m S ≠ 0 := by
  unfold Lm; rw [List.mem_filter, mem_bigs]; simp

private lemma Lm_mem {m : Fam} (hv : Valid m) : Lm m ∈ fam := by
  refine List.mem_toFinset.2 (fams_mem (fun S => m S ≠ 0) bigs (by decide +kernel) ?_)
  intro S _ T' _ h1 h2 hne
  by_contra hc
  rcases hv.1 S T' hne (by omega) with h | h
  · exact h1 h
  · exact h2 h

/-- The pattern with family `F` and `l i` more atoms under the coatom `i` alone than needed. -/
private def build (F : List B4) (l : Fin 4 → ℕ) : Fam := fun S =>
  if S ∈ F then 1 else if S.card = 1 then ∑ i ∈ S, (l i + if i ∈ Un F then 1 else 0) else 0

private lemma sum_single_sets (m : Fam) :
    ∑ S : B4, (if S.card = 1 then m S else 0) = ∑ i, m {i} := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun S : B4 => S.card = 1) = Finset.univ.image fun i => {i} := by
    decide +kernel
  rw [this, Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]

private lemma sum_pattern {m : Fam} (h1 : ∀ S, 2 ≤ S.card → m S ≤ 1) (h0 : m ∅ = 0) :
    ∑ S, m S = (Lm m).length + ∑ i, m {i} := by
  have hn : (Lm m).Nodup := List.Nodup.filter _ (by decide +kernel)
  have h2 : (Lm m).length = ∑ S : B4, (if S ∈ Lm m then 1 else 0) := by
    rw [← List.toFinset_card_of_nodup hn, Finset.card_eq_sum_ones, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp
  rw [← sum_single_sets, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : 2 ≤ S.card
  · have := h1 S hS
    by_cases hm : m S = 0
    · rw [if_neg (by rw [mem_Lm]; tauto), hm]; simp
    · rw [if_pos ((mem_Lm _ _).2 ⟨hS, hm⟩), if_neg (by omega)]; omega
  · rw [if_neg (by rw [mem_Lm]; tauto)]
    by_cases hc : S.card = 1
    · rw [if_pos hc, zero_add]
    · have : S = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [if_neg hc, this, h0]

private lemma build_single (F : List B4) (hF : F ∈ fam) (l : Fin 4 → ℕ) (i : Fin 4) :
    build F l {i} = l i + if i ∈ Un F then 1 else 0 := by
  unfold build
  rw [if_neg, if_pos (Finset.card_singleton i), Finset.sum_singleton]
  intro h
  have := (fam_spec F hF).2.2.2 _ h
  simp at this

private lemma build_big {F : List B4} (hF : F ∈ fam) (l : Fin 4 → ℕ) {S : B4} (hS : 2 ≤ S.card) :
    build F l S = if S ∈ F then 1 else 0 := by
  unfold build
  rw [if_neg (show ¬ S.card = 1 by omega)]

private lemma build_valid {F : List B4} (hF : F ∈ fam) (l : Fin 4 → ℕ) : Valid (build F l) := by
  obtain ⟨-, -, hp, hb⟩ := fam_spec F hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S T' hne h
    have h1 : 2 ≤ S.card := h.trans (Finset.card_le_card Finset.inter_subset_left)
    have h2 : 2 ≤ T'.card := h.trans (Finset.card_le_card Finset.inter_subset_right)
    rw [build_big hF l h1, build_big hF l h2]
    by_cases hS : S ∈ F
    · by_cases hT : T' ∈ F
      · have := hp S hS T' hT hne; omega
      · right; rw [if_neg hT]
    · left; rw [if_neg hS]
  · intro S hS
    rw [build_big hF l hS]; split_ifs <;> omega
  · unfold build
    rw [if_neg (fun h => by have := hb _ h; simp at this), if_neg (by simp)]
  · intro i
    by_cases hi : i ∈ Un F
    · refine ⟨{i}, Finset.mem_singleton_self i, ?_⟩
      rw [build_single F hF, if_pos hi]; omega
    · unfold Un at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hi
      obtain ⟨S, hS, hiS⟩ := hi
      refine ⟨S, hiS, ?_⟩
      unfold build; rw [if_pos hS]; exact one_ne_zero

private lemma Lm_build {F : List B4} (hF : F ∈ fam) (l : Fin 4 → ℕ) : Lm (build F l) = F := by
  conv_rhs => rw [← (fam_spec F hF).1]
  unfold Lm
  refine List.filter_congr fun S hS => ?_
  rw [build_big hF l ((mem_bigs S).1 hS)]
  by_cases h : S ∈ F <;> simp [h]

private lemma sum_build {F : List B4} (hF : F ∈ fam) (l : Fin 4 → ℕ) :
    ∑ S, build F l S = wt F + ∑ i, l i := by
  have hv := build_valid hF l
  rw [sum_pattern hv.2.1 hv.2.2.1, Lm_build hF, Finset.sum_congr rfl fun i _ => build_single F hF l i,
    Finset.sum_add_distrib]
  unfold wt
  have : ∑ i, (if i ∈ Un F then 1 else 0) = (Un F).card := by simp
  rw [this]; ring

private lemma single_ne {m : Fam} (hv : Valid m) {i : Fin 4} (hi : i ∈ Un (Lm m)) :
    m {i} ≠ 0 := by
  obtain ⟨S, hS, h0⟩ := hv.2.2.2 i
  unfold Un at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h1 : S.card ≤ 1 := by
    by_contra hc
    exact hi S ((mem_Lm _ _).2 ⟨by omega, h0⟩) hS
  have : S = {i} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hS)
    (by simpa using h1)).symm
  rwa [← this]

private lemma build_unbuild {m : Fam} (hv : Valid m) :
    build (Lm m) (fun i => m {i} - if i ∈ Un (Lm m) then 1 else 0) = m := by
  have hF := Lm_mem hv
  funext S
  by_cases hS : 2 ≤ S.card
  · rw [build_big hF _ hS]
    have h1 := hv.2.1 S hS
    by_cases hm : m S = 0
    · rw [if_neg (fun h => ((mem_Lm _ _).1 h).2 hm), hm]
    · rw [if_pos ((mem_Lm _ _).2 ⟨hS, hm⟩)]; omega
  · by_cases hc : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      rw [build_single _ hF]
      by_cases hi : i ∈ Un (Lm m)
      · have := single_ne hv hi
        rw [if_pos hi]; omega
      · rw [if_neg hi]; omega
    · have h0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [h0, hv.2.2.1]; exact (build_valid hF _).2.2.1

/-- `g` fixes the pattern `m`. -/
private def Minv (g : Equiv.Perm (Fin 4)) (m : Fam) : Prop := ∀ S, m (S.map g.toEmbedding) = m S

private instance (g : Equiv.Perm (Fin 4)) (m : Fam) : Decidable (Minv g m) := by
  unfold Minv; infer_instance

private lemma Un_inv {g : Equiv.Perm (Fin 4)} {F : List B4} (h : Finv g F) (i : Fin 4) :
    g i ∈ Un F ↔ i ∈ Un F := by
  unfold Un
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro H S hS hi
    exact H _ ((h S).1 hS) (Finset.mem_map_of_mem g.toEmbedding hi)
  · intro H S hS hi
    have h1 : (S.map g.symm.toEmbedding).map g.toEmbedding = S := map_symm_map g.symm S
    have h2 := (h (S.map g.symm.toEmbedding)).2 (by rw [h1]; exact hS)
    refine H _ h2 (Finset.mem_map.2 ⟨g i, hi, by simp⟩)

private lemma Finv_of_Minv {g : Equiv.Perm (Fin 4)} {m : Fam} (h : Minv g m) : Finv g (Lm m) := by
  intro S
  rw [mem_Lm, mem_Lm, Finset.card_map, h S]

private lemma map_single (g : Equiv.Perm (Fin 4)) (i : Fin 4) :
    ({i} : B4).map g.toEmbedding = {g i} := by simp

private lemma Minv_build {g : Equiv.Perm (Fin 4)} {F : List B4} (hF : F ∈ fam) (h : Finv g F)
    {l : Fin 4 → ℕ} (hl : ∀ i, l (g i) = l i) : Minv g (build F l) := by
  intro S
  unfold build
  rw [Finset.card_map, Finset.sum_map]
  by_cases hS : S ∈ F
  · rw [if_pos hS, if_pos ((h S).1 hS)]
  · rw [if_neg hS, if_neg (fun h' => hS ((h S).2 h'))]
    split_ifs
    · refine Finset.sum_congr rfl fun i _ => ?_
      show l (g i) + (if g i ∈ Un F then 1 else 0) = _
      rw [hl, if_congr (Un_inv h i) rfl rfl]
    · rfl

private noncomputable def pat (n : ℕ) : Finset Fam := by
  classical exact (Finset.univ.piAntidiag n).filter Valid

private lemma mem_pat (n : ℕ) (m : Fam) : m ∈ pat n ↔ Valid m ∧ ∑ S, m S = n := by
  classical
  unfold pat
  rw [Finset.mem_filter, Finset.mem_piAntidiag]
  constructor
  · rintro ⟨⟨h, _⟩, hv⟩; exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩; exact ⟨⟨h, fun _ _ => Finset.mem_univ _⟩, hv⟩

/-- The number of patterns with `n` atoms that are fixed by `g`. -/
private noncomputable def cnt (g : Equiv.Perm (Fin 4)) (n : ℕ) : ℕ :=
  ((pat n).filter (Minv g)).card

/-- The number of functions with sum `k` that are constant on the cycles of `g`. -/
private def lon (g : Equiv.Perm (Fin 4)) (k : ℕ) : ℕ :=
  ((Finset.univ.piAntidiag k).filter fun l : Fin 4 → ℕ => ∀ i, l (g i) = l i).card

private lemma fiber_card (g : Equiv.Perm (Fin 4)) (n : ℕ) {F : List B4} (hF : F ∈ fam)
    (hinv : Finv g F) :
    (((pat n).filter (Minv g)).filter fun m => Lm m = F).card =
      if wt F ≤ n then lon g (n - wt F) else 0 := by
  split_ifs with hn
  · unfold lon
    symm
    refine Finset.card_nbij' (build F) (fun m i => m {i} - if i ∈ Un F then 1 else 0) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.coe_filter, Finset.mem_piAntidiag, Set.mem_setOf_eq] at hl
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, mem_pat]
      refine ⟨⟨⟨build_valid hF l, ?_⟩, Minv_build hF hinv hl.2⟩, Lm_build hF l⟩
      rw [sum_build hF, hl.1.1]; omega
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, mem_pat] at hm
      obtain ⟨⟨⟨hv, hs⟩, hi⟩, rfl⟩ := hm
      simp only [Finset.coe_filter, Finset.mem_piAntidiag, Set.mem_setOf_eq]
      refine ⟨⟨?_, fun _ _ => Finset.mem_univ _⟩, fun i => ?_⟩
      · have h := sum_build hF fun i => m {i} - if i ∈ Un (Lm m) then 1 else 0
        rw [build_unbuild hv, hs] at h
        show ∑ i, (m {i} - if i ∈ Un (Lm m) then 1 else 0) = _
        omega
      · show m {g i} - (if g i ∈ Un (Lm m) then 1 else 0) = _
        rw [if_congr (Un_inv hinv i) rfl rfl, ← map_single, hi]
    · intro l _
      funext i
      show build F l {i} - (if i ∈ Un F then 1 else 0) = l i
      rw [build_single F hF]; omega
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, mem_pat] at hm
      obtain ⟨⟨⟨hv, hs⟩, hi⟩, rfl⟩ := hm
      exact build_unbuild hv
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hF'
    rw [Finset.mem_filter, mem_pat] at hm
    obtain ⟨⟨hv, hs⟩, hi⟩ := hm
    subst hF'
    have h := sum_build hF fun i => m {i} - if i ∈ Un (Lm m) then 1 else 0
    rw [build_unbuild hv, hs] at h
    omega

private lemma cnt_eq (g : Equiv.Perm (Fin 4)) (n : ℕ) :
    cnt g n = ∑ F ∈ fam.filter (Finv g), if wt F ≤ n then lon g (n - wt F) else 0 := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := Lm) (t := fam.filter (Finv g))]
  · refine Finset.sum_congr rfl fun F hF => ?_
    rw [Finset.mem_filter] at hF
    exact fiber_card g n hF.1 hF.2
  · intro m hm
    have hm := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Lm_mem ((mem_pat _ _).1 hm.1).1, Finv_of_Minv hm.2⟩)

private lemma act_mul (g h : Equiv.Perm (Fin 4)) (m : Fam) : act (g * h) m = act g (act h m) := by
  funext S
  unfold act
  congr 1
  ext i
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨g.symm j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

private lemma act_one (m : Fam) : act 1 m = m := by
  funext S
  unfold act
  congr 1
  ext i; simp

private lemma act_valid (g : Equiv.Perm (Fin 4)) {m : Fam} (hv : Valid m) : Valid (act g m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S S' hne h
    refine hv.1 _ _ (fun h' => hne (Finset.map_injective _ h')) ?_
    rw [← Finset.map_inter, Finset.card_map]; exact h
  · intro S hS
    exact hv.2.1 _ (by rw [Finset.card_map]; exact hS)
  · exact hv.2.2.1
  · intro i
    obtain ⟨S, hS, h0⟩ := hv.2.2.2 (g.symm i)
    refine ⟨S.map g.toEmbedding, Finset.mem_map.2 ⟨_, hS, by simp⟩, ?_⟩
    unfold act; rw [map_symm_map]; exact h0

private lemma act_sum (g : Equiv.Perm (Fin 4)) (m : Fam) : ∑ S, act g m S = ∑ S, m S := by
  exact Equiv.sum_comp (Equiv.finsetCongr g.symm) m

private lemma act_fix (g : Equiv.Perm (Fin 4)) (m : Fam) : act g m = m ↔ Minv g m := by
  constructor
  · intro h S
    conv_lhs => rw [← h]
    unfold act; rw [map_symm_map]
  · intro h
    funext S
    have h1 : (S.map g.symm.toEmbedding).map g.toEmbedding = S := map_symm_map g.symm S
    have := h (S.map g.symm.toEmbedding)
    rw [h1] at this
    exact this.symm

private abbrev Pat (n : ℕ) := {m : Fam // m ∈ pat n}

private lemma act_mem (g : Equiv.Perm (Fin 4)) {n : ℕ} {m : Fam} (h : m ∈ pat n) :
    act g m ∈ pat n := by
  rw [mem_pat] at h ⊢
  exact ⟨act_valid g h.1, by rw [act_sum]; exact h.2⟩

private instance (n : ℕ) : MulAction (Equiv.Perm (Fin 4)) (Pat n) where
  smul g p := ⟨act g p.1, act_mem g p.2⟩
  one_smul p := Subtype.ext (act_one p.1)
  mul_smul g h p := Subtype.ext (act_mul g h p.1)

private lemma smul_val {n : ℕ} (g : Equiv.Perm (Fin 4)) (p : Pat n) : (g • p).1 = act g p.1 := rfl

private lemma card_fixed (g : Equiv.Perm (Fin 4)) (n : ℕ) :
    Nat.card (MulAction.fixedBy (Pat n) g) = cnt g n := by
  unfold cnt
  have e : MulAction.fixedBy (Pat n) g ≃ {m // m ∈ (pat n).filter (Minv g)} :=
    { toFun := fun p => ⟨p.1.1, Finset.mem_filter.2 ⟨p.1.2,
        (act_fix g _).1 (congrArg Subtype.val (MulAction.mem_fixedBy.1 p.2))⟩⟩
      invFun := fun m => ⟨⟨m.1, (Finset.mem_filter.1 m.2).1⟩, MulAction.mem_fixedBy.2
        (Subtype.ext ((act_fix g _).2 (Finset.mem_filter.1 m.2).2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma cnt_conj (g h : Equiv.Perm (Fin 4)) (n : ℕ) : cnt (h * g * h⁻¹) n = cnt g n := by
  unfold cnt
  symm
  refine Finset.card_nbij' (act h) (act h⁻¹) ?_ ?_ ?_ ?_
  · intro m hm
    have hm := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨act_mem h hm.1, ?_⟩)
    rw [← act_fix, act_mul, act_mul, ← act_mul h⁻¹ h, inv_mul_cancel, act_one,
      (act_fix g m).2 hm.2]
  · intro m hm
    have hm := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨act_mem _ hm.1, ?_⟩)
    have h1 := (act_fix _ m).2 hm.2
    rw [← act_fix]
    conv_rhs => rw [← h1]
    rw [← act_mul, ← act_mul]; congr 1; group
  · intro m _
    show act h⁻¹ (act h m) = m
    rw [← act_mul, inv_mul_cancel, act_one]
  · intro m _
    show act h (act h⁻¹ m) = m
    rw [← act_mul, mul_inv_cancel, act_one]

/-- One permutation of each cycle type. -/
private def rep : Fin 5 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3]

private lemma cl_exists : ∀ g : Equiv.Perm (Fin 4), ∃ k, ∃ h, h * rep k * h⁻¹ = g := by
  decide +kernel

private lemma sum_perm (f : Equiv.Perm (Fin 4) → ℕ) (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∑ g, f g = f (rep 0) + 6 * f (rep 1) + 3 * f (rep 2) + 8 * f (rep 3) + 6 * f (rep 4) := by
  have h1 : ∀ k, (Finset.univ.filter fun g => ∃ h, h * rep k * h⁻¹ = g).card = ![1, 6, 3, 8, 6] k := by
    decide +kernel
  have h2 : (Finset.univ : Finset (Equiv.Perm (Fin 4))) =
      Finset.univ.biUnion fun k => Finset.univ.filter fun g => ∃ h, h * rep k * h⁻¹ = g := by
    ext g; simpa using cl_exists g
  rw [h2, Finset.sum_biUnion]
  · have h3 : ∀ k ∈ (Finset.univ : Finset (Fin 5)),
        ∑ g ∈ (Finset.univ.filter fun g => ∃ h, h * rep k * h⁻¹ = g), f g
          = ![1, 6, 3, 8, 6] k * f (rep k) := by
      intro k _
      rw [← h1 k, Finset.sum_const_nat]
      intro g hg
      obtain ⟨h, rfl⟩ := (Finset.mem_filter.1 hg).2
      exact hf _ _
    rw [Finset.sum_congr rfl h3]
    simp [Fin.sum_univ_five]
  · have h4 : ∀ k k' : Fin 5, k ≠ k' → Disjoint
        (Finset.univ.filter fun g : Equiv.Perm (Fin 4) => ∃ h, h * rep k * h⁻¹ = g)
        (Finset.univ.filter fun g => ∃ h, h * rep k' * h⁻¹ = g) := by decide +kernel
    exact fun k _ k' _ h => h4 k k' h

open PowerSeries

/-- The series of the numbers divisible by `w`; for `w = 0` this is `1`. -/
private noncomputable def H (w : ℕ) : PowerSeries ℤ := mk fun k => if w ∣ k then 1 else 0

private lemma H_zero : H 0 = 1 := by
  ext k
  rw [H, coeff_mk, coeff_one]
  simp [zero_dvd_iff]

private lemma H_mul (w : ℕ) (hw : 0 < w) : H w * (1 - X ^ w) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one, H, coeff_mk]
  by_cases h : w ≤ k
  · rw [if_pos h, coeff_mk, if_neg (by omega : k ≠ 0)]
    have : w ∣ k ↔ w ∣ k - w := 
      ⟨fun h1 => Nat.dvd_sub h1 dvd_rfl, fun h1 => by
        have := Nat.dvd_add h1 (dvd_refl w)
        rwa [Nat.sub_add_cancel h] at this⟩
    rw [if_congr this rfl rfl, sub_self]
  · rw [if_neg h, sub_zero]
    by_cases h0 : k = 0
    · simp [h0]
    · rw [if_neg h0, if_neg]
      exact fun h' => h (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h')

private lemma H_prod (w : Fin 4 → ℕ) (k : ℕ) : coeff k (∏ i, H (w i)) =
    (((Finset.univ.piAntidiag k).filter fun l : Fin 4 → ℕ => ∀ i, w i ∣ l i).card : ℤ) := by
  rw [coeff_prod, Finset.card_filter]
  push_cast
  refine Finset.sum_nbij' (fun l => ⇑l) (fun l => Finsupp.equivFunOnFinite.symm l) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    rw [Finset.mem_piAntidiag]
    exact ⟨hl.1, fun _ _ => Finset.mem_univ _⟩
  · intro l hl
    rw [Finset.mem_piAntidiag] at hl
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨hl.1, Finset.subset_univ _⟩
  · intro l _; ext i; rfl
  · intro l _; rfl
  · intro l _
    simp only [H, coeff_mk]
    rw [Finset.prod_ite_zero]
    simp

private lemma lon_series (g : Equiv.Perm (Fin 4)) (w : Fin 4 → ℕ) (f f' : (Fin 4 → ℕ) → Fin 4 → ℕ)
    (h1 : ∀ l, (∀ i, l (g i) = l i) → ∑ i, f l i = ∑ i, l i ∧ (∀ i, w i ∣ f l i) ∧ f' (f l) = l)
    (h2 : ∀ l, (∀ i, w i ∣ l i) → ∑ i, f' l i = ∑ i, l i ∧ (∀ i, f' l (g i) = f' l i) ∧
      f (f' l) = l) :
    (mk fun k => (lon g k : ℤ)) = ∏ i, H (w i) := by
  ext k
  rw [coeff_mk, H_prod]
  unfold lon
  congr 1
  refine Finset.card_nbij' f f' ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_piAntidiag, Set.mem_setOf_eq] at hl ⊢
    obtain ⟨a, b, _⟩ := h1 l hl.2
    exact ⟨⟨a.trans hl.1.1, fun _ _ => Finset.mem_univ _⟩, b⟩
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_piAntidiag, Set.mem_setOf_eq] at hl ⊢
    obtain ⟨a, b, _⟩ := h2 l hl.2
    exact ⟨⟨a.trans hl.1.1, fun _ _ => Finset.mem_univ _⟩, b⟩
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_piAntidiag, Set.mem_setOf_eq] at hl
    exact (h1 l hl.2).2.2
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_piAntidiag, Set.mem_setOf_eq] at hl
    exact (h2 l hl.2).2.2

private lemma lon0 : (mk fun k => (lon (rep 0) k : ℤ)) * (1 - X) ^ 4 = 1 := by
  rw [lon_series (rep 0) (fun _ => 1) id id (fun l _ => ⟨rfl, fun _ => one_dvd _, rfl⟩)
    (fun l _ => ⟨rfl, fun _ => rfl, rfl⟩)]
  have h := H_mul 1 one_pos
  rw [pow_one] at h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, h, one_pow]

private lemma lon1 : (mk fun k => (lon (rep 1) k : ℤ)) * ((1 - X ^ 2) * (1 - X) ^ 2) = 1 := by
  have e0 : rep 1 0 = 1 := by decide
  have e1 : rep 1 1 = 0 := by decide
  have e2 : rep 1 2 = 2 := by decide
  have e3 : rep 1 3 = 3 := by decide
  rw [lon_series (rep 1) ![2, 0, 1, 1] (fun l => ![2 * l 0, 0, l 2, l 3])
    (fun l => ![l 0 / 2, l 0 / 2, l 2, l 3])]
  · have h := H_mul 1 one_pos
    have h2 := H_mul 2 two_pos
    rw [pow_one] at h
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val, H_zero]
    linear_combination H 1 * H 1 * (1 - X) ^ 2 * h2 + (H 1 * (1 - X) + 1) * h
  · intro l hl
    have a := hl 0
    simp only [e0] at a
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, a]; ring
    · intro i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp [a]
  · intro l hl
    obtain ⟨c, hc⟩ : 2 ∣ l 0 := hl 0
    have b : l 1 = 0 := zero_dvd_iff.1 (hl 1)
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, b, hc]; ring
    · intro i; fin_cases i <;> simp [e0, e1, e2, e3]
    · funext i; fin_cases i <;> simp [b, hc]

private lemma lon2 : (mk fun k => (lon (rep 2) k : ℤ)) * (1 - X ^ 2) ^ 2 = 1 := by
  have e0 : rep 2 0 = 1 := by decide
  have e1 : rep 2 1 = 0 := by decide
  have e2 : rep 2 2 = 3 := by decide
  have e3 : rep 2 3 = 2 := by decide
  rw [lon_series (rep 2) ![2, 0, 2, 0] (fun l => ![2 * l 0, 0, 2 * l 2, 0])
    (fun l => ![l 0 / 2, l 0 / 2, l 2 / 2, l 2 / 2])]
  · have h2 := H_mul 2 two_pos
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val, H_zero]
    linear_combination (H 2 * (1 - X ^ 2) + 1) * h2
  · intro l hl
    have a := hl 0
    have a' := hl 2
    simp only [e0, e2] at a a'
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, a, a']; ring
    · intro i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp [a, a']
  · intro l hl
    obtain ⟨c, hc⟩ : 2 ∣ l 0 := hl 0
    have b : l 1 = 0 := zero_dvd_iff.1 (hl 1)
    obtain ⟨d, hd⟩ : 2 ∣ l 2 := hl 2
    have b' : l 3 = 0 := zero_dvd_iff.1 (hl 3)
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, b, hc, b', hd]; ring
    · intro i; fin_cases i <;> simp [e0, e1, e2, e3]
    · funext i; fin_cases i <;> simp [b, hc, b', hd]

private lemma lon3 : (mk fun k => (lon (rep 3) k : ℤ)) * ((1 - X ^ 3) * (1 - X)) = 1 := by
  have e0 : rep 3 0 = 1 := by decide
  have e1 : rep 3 1 = 2 := by decide
  have e2 : rep 3 2 = 0 := by decide
  have e3 : rep 3 3 = 3 := by decide
  rw [lon_series (rep 3) ![3, 0, 0, 1] (fun l => ![3 * l 0, 0, 0, l 3])
    (fun l => ![l 0 / 3, l 0 / 3, l 0 / 3, l 3])]
  · have h := H_mul 1 one_pos
    have h2 := H_mul 3 three_pos
    rw [pow_one] at h
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val, H_zero]
    linear_combination H 1 * (1 - X) * h2 + h
  · intro l hl
    have a := hl 0
    have a' := hl 1
    simp only [e0, e1] at a a'
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, a, a']; ring
    · intro i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp [a, a']
  · intro l hl
    obtain ⟨c, hc⟩ : 3 ∣ l 0 := hl 0
    have b : l 1 = 0 := zero_dvd_iff.1 (hl 1)
    have b' : l 2 = 0 := zero_dvd_iff.1 (hl 2)
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, b, hc, b']; ring
    · intro i; fin_cases i <;> simp [e0, e1, e2, e3]
    · funext i; fin_cases i <;> simp [b, hc, b']

private lemma lon4 : (mk fun k => (lon (rep 4) k : ℤ)) * (1 - X ^ 4) = 1 := by
  have e0 : rep 4 0 = 1 := by decide
  have e1 : rep 4 1 = 2 := by decide
  have e2 : rep 4 2 = 3 := by decide
  have e3 : rep 4 3 = 0 := by decide
  rw [lon_series (rep 4) ![4, 0, 0, 0] (fun l => ![4 * l 0, 0, 0, 0])
    (fun l => ![l 0 / 4, l 0 / 4, l 0 / 4, l 0 / 4])]
  · have h2 := H_mul 4 four_pos
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val, H_zero]
    linear_combination h2
  · intro l hl
    have a := hl 0
    have a' := hl 1
    have a'' := hl 2
    simp only [e0, e1, e2] at a a' a''
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, a, a', a'']; ring
    · intro i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp [a, a', a'']
  · intro l hl
    obtain ⟨c, hc⟩ : 4 ∣ l 0 := hl 0
    have b : l 1 = 0 := zero_dvd_iff.1 (hl 1)
    have b' : l 2 = 0 := zero_dvd_iff.1 (hl 2)
    have b'' : l 3 = 0 := zero_dvd_iff.1 (hl 3)
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four, b, hc, b', b'']; ring
    · intro i; fin_cases i <;> simp [e0, e1, e2, e3]
    · funext i; fin_cases i <;> simp [b, hc, b', b'']

private lemma wt_lt : ∀ F ∈ fam, wt F < 7 := by
  have h : ∀ F ∈ fams bigs, wt F < 7 := by decide +kernel
  exact fun F hF => h F (List.mem_toFinset.1 hF)

private lemma cnt_series (g : Equiv.Perm (Fin 4)) (v : Fin 7 → ℕ)
    (hv : ∀ j : Fin 7, ((fam.filter (Finv g)).filter fun F => wt F = j).card = v j) :
    (mk fun n => (cnt g n : ℤ)) = (∑ j, (v j : PowerSeries ℤ) * X ^ (j : ℕ)) *
      mk fun k => (lon g k : ℤ) := by
  have h1 : (∑ j, (v j : PowerSeries ℤ) * X ^ (j : ℕ)) =
      ∑ F ∈ fam.filter (Finv g), (X : PowerSeries ℤ) ^ wt F := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := fam.filter (Finv g)) (t := Finset.range 7) (g := wt)
      (fun F hF => Finset.mem_range.2 (wt_lt F (Finset.mem_filter.1 hF).1)),
      ← Fin.sum_univ_eq_sum_range (fun j => ∑ F ∈ (fam.filter (Finv g)).filter fun F => wt F = j,
        (X : PowerSeries ℤ) ^ wt F) 7]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hv j, Finset.sum_congr rfl (g := fun _ => (X : PowerSeries ℤ) ^ (j : ℕ)), Finset.sum_const,
      nsmul_eq_mul]
    intro F hF
    rw [(Finset.mem_filter.1 hF).2]
  rw [h1, Finset.sum_mul]
  ext n
  rw [coeff_mk, cnt_eq, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [coeff_X_pow_mul', coeff_mk]

private lemma num0 : ∀ j : Fin 7, ((fam.filter (Finv (rep 0))).filter fun F => wt F = j).card =
    ![0, 1, 19, 46, 24, 6, 1] j := by decide +kernel
private lemma num1 : ∀ j : Fin 7, ((fam.filter (Finv (rep 1))).filter fun F => wt F = j).card =
    ![0, 1, 5, 8, 8, 2, 1] j := by decide +kernel
private lemma num2 : ∀ j : Fin 7, ((fam.filter (Finv (rep 2))).filter fun F => wt F = j).card =
    ![0, 1, 3, 6, 4, 2, 1] j := by decide +kernel
private lemma num3 : ∀ j : Fin 7, ((fam.filter (Finv (rep 3))).filter fun F => wt F = j).card =
    ![0, 1, 1, 1, 3, 0, 1] j := by decide +kernel
private lemma num4 : ∀ j : Fin 7, ((fam.filter (Finv (rep 4))).filter fun F => wt F = j).card =
    ![0, 1, 1, 0, 2, 0, 1] j := by decide +kernel

private instance (n : ℕ) : Finite (Pat n) := inferInstance

private noncomputable def orb (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Pat n))

private lemma burnside (n : ℕ) : cnt (rep 0) n + 6 * cnt (rep 1) n + 3 * cnt (rep 2) n
    + 8 * cnt (rep 3) n + 6 * cnt (rep 4) n = orb n * 24 := by
  classical
  rw [← sum_perm (fun g => cnt g n) (fun g h => cnt_conj g h n)]
  have : ∀ g : Equiv.Perm (Fin 4), Fintype (MulAction.fixedBy (Pat n) g) := fun g => Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Pat n)) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin 4)) (Pat n)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  unfold orb
  rw [Nat.card_eq_fintype_card, show 24 = Nat.factorial 4 from rfl, ← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← card_fixed, Nat.card_eq_fintype_card]

private lemma orb_series : (mk fun n => (orb n : ℤ)) *
      ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) =
    X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7
        + 3 * X ^ 8) := by
  have h : (mk fun n => (cnt (rep 0) n : ℤ)) + 6 * (mk fun n => (cnt (rep 1) n : ℤ))
      + 3 * (mk fun n => (cnt (rep 2) n : ℤ)) + 8 * (mk fun n => (cnt (rep 3) n : ℤ))
      + 6 * (mk fun n => (cnt (rep 4) n : ℤ)) = 24 * mk fun n => (orb n : ℤ) := by
    have e3 : (3 : PowerSeries ℤ) = C 3 := (map_ofNat C 3).symm
    have e6 : (6 : PowerSeries ℤ) = C 6 := (map_ofNat C 6).symm
    have e8 : (8 : PowerSeries ℤ) = C 8 := (map_ofNat C 8).symm
    have e24 : (24 : PowerSeries ℤ) = C 24 := (map_ofNat C 24).symm
    rw [e3, e6, e8, e24]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mk]
    have := burnside n
    push_cast [← Nat.cast_inj (R := ℤ)] at this
    linarith
  rw [cnt_series _ _ num0, cnt_series _ _ num1, cnt_series _ _ num2, cnt_series _ _ num3,
    cnt_series _ _ num4] at h
  simp only [Fin.sum_univ_seven, Matrix.cons_val] at h
  have h24 : (24 : PowerSeries ℤ) ≠ 0 := by
    intro h0
    have := congrArg (constantCoeff (R := ℤ)) h0
    rw [map_ofNat, map_zero] at this
    norm_num at this
  apply mul_left_cancel₀ h24
  have l0 := lon0
  have l1 := lon1
  have l2 := lon2
  have l3 := lon3
  have l4 := lon4
  generalize (mk fun n => (orb n : ℤ)) = A at *
  generalize (mk fun k => (lon (rep 0) k : ℤ)) = G0 at *
  generalize (mk fun k => (lon (rep 1) k : ℤ)) = G1 at *
  generalize (mk fun k => (lon (rep 2) k : ℤ)) = G2 at *
  generalize (mk fun k => (lon (rep 3) k : ℤ)) = G3 at *
  generalize (mk fun k => (lon (rep 4) k : ℤ)) = G4 at *
  norm_num at h
  generalize (X : PowerSeries ℤ) = x at *
  linear_combination (-(1 - x) ^ 4 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) * h
    + (x + 19 * x ^ 2 + 46 * x ^ 3 + 24 * x ^ 4 + 6 * x ^ 5 + x ^ 6)
      * ((1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) * l0
    + 6 * (x + 5 * x ^ 2 + 8 * x ^ 3 + 8 * x ^ 4 + 2 * x ^ 5 + x ^ 6)
      * ((1 - x) * (1 + x) * (1 + x ^ 2) * (1 + x + x ^ 2)) * l1
    + 3 * (x + 3 * x ^ 2 + 6 * x ^ 3 + 4 * x ^ 4 + 2 * x ^ 5 + x ^ 6)
      * ((1 - x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2)) * l2
    + 8 * (x + x ^ 2 + x ^ 3 + 3 * x ^ 4 + x ^ 6)
      * ((1 - x) ^ 2 * (1 + x) ^ 2 * (1 + x ^ 2)) * l3
    + 6 * (x + x ^ 2 + 2 * x ^ 4 + x ^ 6)
      * ((1 - x) ^ 3 * (1 + x) * (1 + x + x ^ 2)) * l4

open OMA.S_oeis_a322599_c2 in
section

private def pointEquiv (N : ℕ) : Point N ≃ Fin N :=
  ⟨Point.idx, Point.mk, fun _ => rfl, fun _ => rfl⟩

private instance (N : ℕ) : Finite (Point N) := Finite.of_equiv _ (pointEquiv N).symm

/-- `e` identifies the lattice `L` with the pattern `m`. -/
private def Has {n : ℕ} (L : RankThreeLattice 4 n) (m : Fam) (e : Point (n + 4 + 2) ≃ T m) : Prop :=
  ∀ x y, L.lattice.le x y ↔ tle (e x) (e y)

private lemma has_exists {n : ℕ} (L : RankThreeLattice 4 n) : ∃ p : Pat n, ∃ e, Has L p.1 e := by
  letI := L.lattice
  letI := L.bounded
  obtain ⟨m, hv, e, he⟩ := exists_pattern (α := Point (n + 4 + 2)) L.graded L.coatoms
  exact ⟨⟨m, (mem_pat _ _).2 ⟨hv, (is_card_atom hv he).symm.trans L.atoms⟩⟩, e, he⟩

private lemma pat_valid {n : ℕ} (p : Pat n) : Valid p.1 := ((mem_pat _ _).1 p.2).1

private lemma same_iff {n : ℕ} {L M : RankThreeLattice 4 n} {p q : Pat n} {e e'}
    (hL : Has L p.1 e) (hM : Has M q.1 e') :
    SameUnlabeled L M ↔ ∃ g : Equiv.Perm (Fin 4), g • p = q := by
  constructor
  · rintro ⟨f, hf⟩
    letI := L.lattice
    letI := L.bounded
    have h1 : Is p.1 e := hL
    have h2 : Is q.1 (f.trans e') := fun x y => (hf x y).symm.trans (hM (f x) (f y))
    obtain ⟨g, hg⟩ := act_of_iso (pat_valid p) (pat_valid q) h1 h2
    exact ⟨g, Subtype.ext hg.symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨ε, hε⟩ := iso_of_act g p.1
    refine ⟨(e.trans ε).trans (Equiv.symm e'), fun x y => ?_⟩
    rw [hM, hL, hε]
    show tle (e' (e'.symm (ε (e x)))) (e' (e'.symm (ε (e y)))) ↔ _
    rw [e'.apply_symm_apply, e'.apply_symm_apply]

/-- The lattice with a given valid pattern. -/
private lemma has_surj {n : ℕ} (p : Pat n) : ∃ L : RankThreeLattice 4 n, ∃ e, Has L p.1 e := by
  classical
  obtain ⟨hv, hs⟩ := (mem_pat _ _).1 p.2
  have hcard : Fintype.card (Fin (n + 4 + 2)) = Fintype.card (T p.1) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_bool, hs]
    omega
  let e : Point (n + 4 + 2) ≃ T p.1 := (pointEquiv _).trans (Fintype.equivOfCardEq hcard)
  choose sup hs1 hs2 hs3 using tlub hv
  choose inf hi1 hi2 hi3 using tglb hv
  letI lat : Lattice (Point (n + 4 + 2)) :=
    { le := fun x y => tle (e x) (e y)
      le_refl := fun x => tle_refl _
      le_trans := fun x y z h h' => tle_trans h h'
      le_antisymm := fun x y h h' => e.injective (tle_antisymm h h')
      sup := fun x y => e.symm (sup (e x) (e y))
      inf := fun x y => e.symm (inf (e x) (e y))
      le_sup_left := fun x y => by
        show tle _ (e (e.symm _)); rw [e.apply_symm_apply]; exact hs1 _ _
      le_sup_right := fun x y => by
        show tle _ (e (e.symm _)); rw [e.apply_symm_apply]; exact hs2 _ _
      sup_le := fun x y z h h' => by
        show tle (e (e.symm _)) _; rw [e.apply_symm_apply]; exact hs3 _ _ _ h h'
      inf_le_left := fun x y => by
        show tle (e (e.symm _)) _; rw [e.apply_symm_apply]; exact hi1 _ _
      inf_le_right := fun x y => by
        show tle (e (e.symm _)) _; rw [e.apply_symm_apply]; exact hi2 _ _
      le_inf := fun x y z h h' => by
        show tle _ (e (e.symm _)); rw [e.apply_symm_apply]; exact hi3 _ _ _ h h' }
  letI bd : BoundedOrder (Point (n + 4 + 2)) :=
    { top := e.symm (Sum.inl true)
      bot := e.symm (Sum.inl false)
      le_top := fun x => by
        show tle _ (e (e.symm _)); rw [e.apply_symm_apply]; exact tle_top _
      bot_le := fun x => by
        show tle (e (e.symm _)) _; rw [e.apply_symm_apply]; exact tle_bot _ }
  have he : Is p.1 e := fun x y => Iff.rfl
  exact ⟨⟨lat, bd, is_flag hv he, (is_card_atom hv he).trans hs, is_card_coatom hv he⟩, e, he⟩

private lemma a_eq (n : ℕ) : a n = orb n := by
  unfold a orb
  choose P hP using fun L : RankThreeLattice 4 n => has_exists L
  choose E hE using hP
  have hrel : ∀ L M, SameUnlabeled L M ↔
      (Quotient.mk'' (P L) : MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Pat n)) =
        Quotient.mk'' (P M) := by
    intro L M
    rw [same_iff (hE L) (hE M), Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    · rintro ⟨g, hg⟩; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  refine Nat.card_congr (Equiv.ofBijective (Quot.lift (fun L => Quotient.mk'' (P L))
    fun L M h => (hrel L M).1 h) ⟨?_, ?_⟩)
  · rintro ⟨L⟩ ⟨M⟩ h
    exact Quot.sound ((hrel L M).2 h)
  · intro q
    induction q using Quotient.inductionOn' with
    | h p =>
      obtain ⟨L, e, he⟩ := has_surj p
      refine ⟨Quot.mk _ L, ?_⟩
      have := (same_iff (hE L) he).1 ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
      obtain ⟨g, hg⟩ := this
      show Quotient.mk'' (P L) = _
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
end

end OMA.P_oeis_a322599_c2

open OMA.S_oeis_a322599_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a322599_c2.main := by
  have h1 : (PowerSeries.mk fun n => (a n : ℤ)) *
        ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) =
      X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7
        + 3 * X ^ 8) := by
    simp only [OMA.P_oeis_a322599_c2.a_eq]
    exact OMA.P_oeis_a322599_c2.orb_series
  refine ⟨h1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  generalize hA : (PowerSeries.mk fun n => (a n : ℤ)) = A at h1
  have hc : ∀ k, coeff k A = a k := fun k => by rw [← hA, coeff_mk]
  have h2 : A - A * X ^ 1 - A * X ^ 2 + C 2 * (A * X ^ 5) - A * X ^ 8 - A * X ^ 9 + A * X ^ 10 =
      X ^ 1 + C 3 * X ^ 2 + C 8 * X ^ 3 + C 17 * X ^ 4 + C 21 * X ^ 5 + C 21 * X ^ 6 + C 16 * X ^ 7
        + C 7 * X ^ 8 + C 3 * X ^ 9 := by
    simp only [map_ofNat]
    linear_combination h1
  have h4 : coeff (m + 10) (X ^ 1 + C 3 * X ^ 2 + C 8 * X ^ 3 + C 17 * X ^ 4 + C 21 * X ^ 5
      + C 21 * X ^ 6 + C 16 * X ^ 7 + C 7 * X ^ 8 + C 3 * X ^ 9 : PowerSeries ℤ) = 0 := by
    simp only [map_add, coeff_C_mul, coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rfl
  have h3 := congrArg (coeff (m + 10)) h2
  rw [h4] at h3
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', hc] at h3
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
    if_pos (by omega)] at h3
  linarith
