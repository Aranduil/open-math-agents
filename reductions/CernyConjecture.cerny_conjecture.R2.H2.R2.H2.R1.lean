import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H2_R2

/-
Reduction of `CernyConjecture.cerny_conjecture.R2.H2.R2.H2` (strongly connected, unbalanced
synchronizing DFAs where every letter has defect at most 1).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. All small state spaces `Fintype.card σ ≤ 3` (`n = 0, 1, 2, 3`):
   - `n = 0` is vacuous from `M.IsSynchronizing`; `n = 1` is synchronized by `[]` (length `0`).
   - For `n = 2`, any non-bijective letter synchronizes in length `1 = (2 - 1)^2`.
   - For `n = 3`, a non-bijective letter `a₀` compresses `univ` to a set `I` of size `≤ 2`, and
     a shortest word `v` merging `I` visits pairwise distinct 2-element subsets of `σ` at every
     proper prefix; since `3.choose 2 = 3`, `v.length ≤ 3`, so `a₀ :: v` synchronizes `M` in
     length `≤ 4 = (3 - 1)^2`.
2. Existence of a defect-1 letter (`∃ a, Nat.card (Set.range (fun x => M.step x a)) = |σ| - 1`)
   whenever `4 ≤ Fintype.card σ` (otherwise every letter is bijective, contradicting
   synchronizability).

The surviving regime (`4 ≤ Fintype.card σ`, with at least one defect-1 letter) is then split
cleanly into automata possessing at least one permutation letter (`H1`, the Černý-extremal
family) and automata in which every letter has exact defect 1 (`H2`).
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2_H2_R1

private lemma evalFrom_bijective_of_all_bij {α σ : Type} (M : DFA α σ)
    (hbij : ∀ a : α, Function.Bijective (fun x : σ => M.step x a)) (w : List α) :
    Function.Bijective (fun x : σ => M.evalFrom x w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons a rest ih =>
    have hcomp : (fun x : σ => M.evalFrom x (a :: rest)) =
        (fun y : σ => M.evalFrom y rest) ∘ (fun x : σ => M.step x a) := rfl
    rw [hcomp]
    exact ih.comp (hbij a)

private lemma exists_nonbij_letter {α σ : Type} [Fintype σ] (M : DFA α σ)
    (hs : M.IsSynchronizing) (hn : 2 ≤ Fintype.card σ) :
    ∃ a : α, ¬ Function.Bijective (fun x : σ => M.step x a) := by
  by_contra hall
  have hall' : ∀ a : α, Function.Bijective (fun x : σ => M.step x a) := fun a => by
    by_contra hnb
    exact hall ⟨a, hnb⟩
  rcases hs with ⟨w, p, hp⟩
  have hbij := evalFrom_bijective_of_all_bij M hall' w
  have hnt : Nontrivial σ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases exists_pair_ne σ with ⟨x, y, hxy⟩
  exact hxy (hbij.1 ((hp x).trans (hp y).symm))

private lemma card_range_eq_image_card {σ : Type} [Fintype σ] [DecidableEq σ] (f : σ → σ) :
    Nat.card (Set.range f) = (Finset.univ.image f).card := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x _
    rcases x.2 with ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact ⟨⟨f a, ⟨a, rfl⟩⟩, Finset.mem_univ _, rfl⟩

private lemma card_range_lt_of_not_bij {σ : Type} [Fintype σ] (f : σ → σ)
    (hnb : ¬ Function.Bijective f) :
    Nat.card (Set.range f) < Fintype.card σ := by
  classical
  have hsub : Nat.card (Set.range f) = (Finset.univ.image f).card :=
    card_range_eq_image_card f
  have hle : (Finset.univ.image f).card ≤ Fintype.card σ := by
    simpa [Finset.card_univ] using Finset.card_le_univ (Finset.univ.image f)
  refine lt_of_le_of_ne (hsub.symm ▸ hle) ?_
  intro heq
  apply hnb
  have hsurj : Function.Surjective f := by
    intro y
    have himg : Finset.univ.image f = Finset.univ := by
      apply Finset.eq_univ_of_card
      omega
    have hy : y ∈ Finset.univ.image f := by rw [himg]; exact Finset.mem_univ y
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma exists_merge_word_le_choose_two {α σ : Type} [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (hs : M.IsSynchronizing) (I : Finset σ) (hI : I.card ≤ 2) :
    ∃ v : List α, (I.image (fun x => M.evalFrom x v)).card ≤ 1 ∧
      v.length ≤ (Fintype.card σ).choose 2 := by
  classical
  have hex : ∃ n : ℕ, ∃ v : List α, v.length = n ∧
      (I.image (fun x => M.evalFrom x v)).card ≤ 1 := by
    rcases hs with ⟨w, p, hp⟩
    refine ⟨w.length, w, rfl, ?_⟩
    have hsub : I.image (fun x => M.evalFrom x w) ⊆ {p} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact Finset.mem_singleton.mpr (hp x)
    exact (Finset.card_le_card hsub).trans (by simp)
  let m : ℕ := Nat.find hex
  obtain ⟨v, hvlen, hvcard⟩ := Nat.find_spec hex
  have hmin : ∀ w : List α, (I.image (fun x => M.evalFrom x w)).card ≤ 1 → m ≤ w.length :=
    fun w hw => Nat.find_min' hex ⟨w, rfl, hw⟩
  refine ⟨v, hvcard, ?_⟩
  rw [hvlen]
  let pref : Fin m → Finset σ := fun k => I.image (fun x => M.evalFrom x (v.take k.val))
  have hcard2 : ∀ k : Fin m, (pref k).card = 2 := by
    intro k
    have hle2 : (pref k).card ≤ 2 := Finset.card_image_le.trans hI
    have hgt1 : 1 < (pref k).card := by
      by_contra hle1
      have hge := hmin (v.take k.val) (Nat.le_of_not_gt hle1)
      have hlt : (v.take k.val).length < m := by
        rw [List.length_take]
        omega
      omega
    omega
  have hinj : Function.Injective pref := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hcontra : ∀ a b : Fin m, a.val < b.val → pref a = pref b → False := by
      intro a b hab heq
      let w' : List α := v.take a.val ++ v.drop b.val
      have himg : I.image (fun x => M.evalFrom x w') = I.image (fun x => M.evalFrom x v) := by
        have h1 : I.image (fun x => M.evalFrom x w') =
            (pref a).image (fun y => M.evalFrom y (v.drop b.val)) := by
          simp only [w', pref, Finset.image_image, Function.comp_def, DFA.evalFrom_of_append]
        have h2 : I.image (fun x => M.evalFrom x v) =
            (pref b).image (fun y => M.evalFrom y (v.drop b.val)) := by
          have hvsplit : v = v.take b.val ++ v.drop b.val := (List.take_append_drop b.val v).symm
          conv_lhs => rw [hvsplit]
          simp only [pref, Finset.image_image, Function.comp_def, DFA.evalFrom_of_append]
        rw [h1, heq, ← h2]
      have hw'card : (I.image (fun x => M.evalFrom x w')).card ≤ 1 := by
        rw [himg]; exact hvcard
      have hw'len : w'.length < m := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        omega
      have hge := hmin w' hw'card
      omega
    rcases hlt_or with h | h
    · exact hcontra i j h hij
    · exact hcontra j i h hij.symm
  have hsub : Finset.univ.image pref ⊆ Finset.univ.powersetCard 2 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard2 k⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Finset.card_powersetCard, Finset.card_univ] at hle
  exact hle

private lemma cerny_small_states {α σ : Type} [Fintype σ] (M : DFA α σ)
    (hs : M.IsSynchronizing) (hn : Fintype.card σ ≤ 3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  by_cases h1 : Fintype.card σ ≤ 1
  · rcases hs with ⟨w₀, p, _⟩
    refine ⟨[], ⟨p, fun q => ?_⟩, by simp⟩
    rw [DFA.evalFrom_nil]
    have hsub : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp h1
    exact Subsingleton.elim q p
  have hn2 : 2 ≤ Fintype.card σ := by omega
  obtain ⟨a₀, ha₀⟩ := exists_nonbij_letter M hs hn2
  have hrange : Nat.card (Set.range (fun x : σ => M.step x a₀)) < Fintype.card σ :=
    card_range_lt_of_not_bij _ ha₀
  let I : Finset σ := Finset.univ.image (fun x : σ => M.step x a₀)
  have hIcard : I.card < Fintype.card σ := by
    have heq : Nat.card (Set.range (fun x : σ => M.step x a₀)) = I.card :=
      card_range_eq_image_card (fun x : σ => M.step x a₀)
    omega
  by_cases h2 : Fintype.card σ = 2
  · have hI1 : I.card ≤ 1 := by omega
    rcases hs with ⟨w₀, p₀, _⟩
    have hp : ∀ q : σ, M.step q a₀ = M.step p₀ a₀ := fun q =>
      Finset.card_le_one_iff.mp hI1
        (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩)
    refine ⟨[a₀], ⟨M.step p₀ a₀, fun q => ?_⟩, ?_⟩
    · simpa [DFA.evalFrom_cons, DFA.evalFrom_nil] using hp q
    · rw [h2]; norm_num
  have h3 : Fintype.card σ = 3 := by omega
  have hI2 : I.card ≤ 2 := by omega
  obtain ⟨v, hvcard, hvlen⟩ := exists_merge_word_le_choose_two M hs I hI2
  rw [h3] at hvlen
  have hchoose3 : Nat.choose 3 2 = 3 := by decide
  rw [hchoose3] at hvlen
  rcases hs with ⟨w₀, p₀, _⟩
  refine ⟨a₀ :: v, ⟨M.evalFrom (M.step p₀ a₀) v, fun q => ?_⟩, ?_⟩
  · have h1m : M.evalFrom (M.step q a₀) v ∈ I.image (fun x => M.evalFrom x v) :=
      Finset.mem_image.mpr ⟨M.step q a₀, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, rfl⟩
    have h2m : M.evalFrom (M.step p₀ a₀) v ∈ I.image (fun x => M.evalFrom x v) :=
      Finset.mem_image.mpr ⟨M.step p₀ a₀, Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩, rfl⟩
    have heq := Finset.card_le_one_iff.mp hvcard h1m h2m
    simpa [DFA.evalFrom_cons] using heq
  · rw [h3, List.length_cons]
    omega

/-- Strongly connected, unbalanced defect-`≤ 1` DFAs with `4 ≤ |σ|`, at least one defect-1
letter, and at least one permutation letter (the Černý-extremal regime). -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ x y : σ, ∃ w : List α, M.evalFrom x w = y) →
    (∀ a : α, Fintype.card σ - 1 ≤ Nat.card (Set.range (fun x : σ => M.step x a))) →
    (∃ a : α, Nat.card (Set.range (fun x : σ => M.step x a)) = Fintype.card σ - 1) →
    (∃ b : α, Function.Bijective (fun x : σ => M.step x b)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

/-- Strongly connected, unbalanced DFAs with `4 ≤ |σ|` in which every letter has exact defect 1
(no permutation letters). -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ x y : σ, ∃ w : List α, M.evalFrom x w = y) →
    (∀ a : α, Nat.card (Set.range (fun x : σ => M.step x a)) = Fintype.card σ - 1) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 α σ _ _ M hs hunbal hstrong hdef
  by_cases hsmall : Fintype.card σ ≤ 3
  · exact cerny_small_states M hs hsmall
  have hge4 : 4 ≤ Fintype.card σ := by omega
  obtain ⟨a₀, ha₀_nb⟩ := exists_nonbij_letter M hs (by omega)
  have ha₀_lt : Nat.card (Set.range (fun x : σ => M.step x a₀)) < Fintype.card σ :=
    card_range_lt_of_not_bij _ ha₀_nb
  have ha₀_ge := hdef a₀
  have hdef1 : ∃ a : α, Nat.card (Set.range (fun x : σ => M.step x a)) = Fintype.card σ - 1 :=
    ⟨a₀, by omega⟩
  by_cases hperm : ∃ b : α, Function.Bijective (fun x : σ => M.step x b)
  · exact h1 M hge4 hs hunbal hstrong hdef hdef1 hperm
  · refine h2 M hge4 hs hunbal hstrong ?_
    intro a
    have hnb : ¬ Function.Bijective (fun x : σ => M.step x a) := fun hb => hperm ⟨a, hb⟩
    have hlt := card_range_lt_of_not_bij _ hnb
    have hge := hdef a
    omega

end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R2_H2_R1
