import OMAStatements.S_max_rook_placements_permutation_grids
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/-!
Horizontal and vertical reflections preserve the number of complete rook placements on a
15 x 15 permutation grid. Applying row reversal if column 7 lies in the top 7 rows and
column reversal if fewer than 4 of the top 7 black columns lie in {0..6} reduces every
permutation in S_15 to one of the 1,716 canonical cuts with column 7 in the bottom 8 rows
and s = |{j < 7 : w.symm j < 7}| in {4, 5, 6, 7}. Splitting by s gives four independent
hypotheses H1 (witness count + s = 7, 1 cut), H2 (s = 6, 49 cuts), H3 (s = 5, 441 cuts),
and H4 (s = 4, 1,225 cuts).
Credit: @tanaeem-moosa (building on Lewis-Won arXiv:2609.03081, @JB-EE, @corashallit, @retiredrats).
-/

namespace OMA.R_max_rook_placements_permutation_grids_R2

open OMA.S_max_rook_placements_permutation_grids
open scoped Classical

private lemma meetsWords_rev (b : Fin 15) (p : Fin 15 → Prop) :
    meetsWords (Fin.revPerm b) (fun i => p (Fin.revPerm i)) ↔ meetsWords b p := by
  have hval : ∀ x : Fin 15, (Fin.revPerm x).val = 14 - x.val := fun x => by
    have hx := x.isLt; change 15 - (x.val + 1) = 14 - x.val; omega
  have hinv : ∀ x : Fin 15, Fin.revPerm (Fin.revPerm x) = x := fun x => by simp [Fin.revPerm]
  have hlt : ∀ a c : Fin 15, Fin.revPerm a < Fin.revPerm c ↔ c < a := fun a c => by
    have ha := a.isLt; have hc := c.isLt
    simp only [Fin.lt_def, hval] at ha hc ⊢; omega
  have hltL : ∀ a c : Fin 15, Fin.revPerm a < c ↔ Fin.revPerm c < a := fun a c => by
    simpa [hinv] using hlt a (Fin.revPerm c)
  have hltR : ∀ a c : Fin 15, a < Fin.revPerm c ↔ c < Fin.revPerm a := fun a c => by
    simpa [hinv] using hlt (Fin.revPerm a) c
  unfold meetsWords
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · rintro ⟨i₀, hi₀⟩
      rcases h2 ⟨Fin.revPerm i₀, (hlt _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨Fin.revPerm i, ⟨(hltL _ _).mpr hi, hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (Fin.revPerm x) ⟨(hlt _ _).mpr hx, by simpa [hinv] using hxp⟩
      simpa [hinv] using congrArg Fin.revPerm this
    · rintro ⟨i₀, hi₀⟩
      rcases h1 ⟨Fin.revPerm i₀, (hlt _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨Fin.revPerm i, ⟨(hltR _ _).mpr hi, hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (Fin.revPerm x) ⟨(hlt _ _).mpr hx, by simpa [hinv] using hxp⟩
      simpa [hinv] using congrArg Fin.revPerm this
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · rintro ⟨i₀, hi₀⟩
      rcases h2 ⟨Fin.revPerm i₀, (hltR _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨Fin.revPerm i,
        ⟨(hlt _ _).mpr (by simpa [hinv] using hi), by simpa [hinv] using hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (Fin.revPerm x) ⟨(hltR _ _).mpr hx, hxp⟩
      simpa [hinv] using congrArg Fin.revPerm this
    · rintro ⟨i₀, hi₀⟩
      rcases h1 ⟨Fin.revPerm i₀, (hltL _ _).mpr hi₀⟩ with ⟨i, ⟨hi, hp⟩, hiu⟩
      refine ⟨Fin.revPerm i,
        ⟨(hlt _ _).mpr (by simpa [hinv] using hi), by simpa [hinv] using hp⟩, ?_⟩
      rintro x ⟨hx, hxp⟩
      have := hiu (Fin.revPerm x) ⟨(hltL _ _).mpr hx, hxp⟩
      simpa [hinv] using congrArg Fin.revPerm this

private lemma rookCount_revRow (w : Equiv.Perm (Fin 15)) :
    rookCount (Fin.revPerm.trans w) = rookCount w := by
  have hinv : ∀ x : Fin 15, Fin.revPerm (Fin.revPerm x) = x := fun x => by simp [Fin.revPerm]
  let revP (P : Finset (Fin 15 × Fin 15)) : Finset (Fin 15 × Fin 15) :=
    P.image (fun p => (Fin.revPerm p.1, p.2))
  have hmem : ∀ P i j, (i, j) ∈ revP P ↔ (Fin.revPerm i, j) ∈ P := by
    intro P i j; simp only [revP, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨i', j', h, heq⟩; rcases Prod.mk.inj heq with ⟨hi, hj⟩
      have : i' = Fin.revPerm i := by rw [← hi, hinv]
      subst this; subst hj; exact h
    · intro h; exact ⟨Fin.revPerm i, j, h, by simp⟩
  have hrev_inv : ∀ P, revP (revP P) = P := fun P => by ext ⟨i, j⟩; rw [hmem, hmem, hinv]
  have hsymm : ∀ j, (Fin.revPerm.trans w).symm j = Fin.revPerm (w.symm j) := fun j => by
    apply (Fin.revPerm.trans w).injective; simp [Equiv.trans_apply]
  have hcomplete : ∀ P, complete (Fin.revPerm.trans w) P ↔ complete w (revP P) := by
    intro P; unfold complete
    have hblk : (∀ i, (i, (Fin.revPerm.trans w) i) ∉ P) ↔ (∀ i, (i, w i) ∉ revP P) := by
      constructor
      · intro h i hi; rw [hmem] at hi
        exact h (Fin.revPerm i) (by simpa [Equiv.trans_apply, hinv] using hi)
      · intro h i hi
        exact h (Fin.revPerm i) ((hmem P (Fin.revPerm i) _).mpr (by simpa [Equiv.trans_apply, hinv] using hi))
    have hrow : (∀ i, meetsWords ((Fin.revPerm.trans w) i) (fun j => (i, j) ∈ P)) ↔
        (∀ i, meetsWords (w i) (fun j => (i, j) ∈ revP P)) := by
      constructor
      · intro h i; convert h (Fin.revPerm i) using 1
        · simp [Equiv.trans_apply]
        · ext j; exact hmem P i j
      · intro h i; convert h (Fin.revPerm i) using 1
        · simp [Equiv.trans_apply]
        · ext j; rw [hmem, hinv]
    have hcol : (∀ j, meetsWords ((Fin.revPerm.trans w).symm j) (fun i => (i, j) ∈ P)) ↔
        (∀ j, meetsWords (w.symm j) (fun i => (i, j) ∈ revP P)) := by
      refine forall_congr' fun j => ?_
      rw [hsymm]
      have : (fun i => (i, j) ∈ P) = (fun i => (Fin.revPerm i, j) ∈ revP P) := by
        funext i; exact propext (by rw [hmem, hinv])
      rw [this]; exact meetsWords_rev (w.symm j) (fun i => (i, j) ∈ revP P)
    rw [hblk, hrow, hcol]
  unfold rookCount
  let e : {P : Finset (Fin 15 × Fin 15) // complete (Fin.revPerm.trans w) P} ≃
      {P : Finset (Fin 15 × Fin 15) // complete w P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨revP P, (hcomplete P).mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨revP P, (hcomplete (revP P)).mpr (by rwa [hrev_inv])⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (hrev_inv P)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (hrev_inv P) }
  exact Fintype.card_congr e

private lemma rookCount_revCol (w : Equiv.Perm (Fin 15)) :
    rookCount (w.trans Fin.revPerm) = rookCount w := by
  have hinv : ∀ x : Fin 15, Fin.revPerm (Fin.revPerm x) = x := fun x => by simp [Fin.revPerm]
  let mapP (P : Finset (Fin 15 × Fin 15)) : Finset (Fin 15 × Fin 15) :=
    P.image (fun p => (p.1, Fin.revPerm p.2))
  have hmem : ∀ P i j, (i, j) ∈ mapP P ↔ (i, Fin.revPerm j) ∈ P := by
    intro P i j; simp only [mapP, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨i', j', h, heq⟩; rcases Prod.mk.inj heq with ⟨hi, hj⟩
      subst hi; have : j' = Fin.revPerm j := by rw [← hj, hinv]
      exact this ▸ h
    · intro h; exact ⟨i, Fin.revPerm j, h, by simp⟩
  have hmap_inv : ∀ P, mapP (mapP P) = P := fun P => by ext ⟨i, j⟩; rw [hmem, hmem, hinv]
  have hsymm : ∀ j, (w.trans Fin.revPerm).symm j = w.symm (Fin.revPerm j) := fun j => by
    apply (w.trans Fin.revPerm).injective; simp [Equiv.trans_apply]
  have hcomplete : ∀ P, complete (w.trans Fin.revPerm) P ↔ complete w (mapP P) := by
    intro P; unfold complete
    have hblk : (∀ i, (i, (w.trans Fin.revPerm) i) ∉ P) ↔ (∀ i, (i, w i) ∉ mapP P) := by
      constructor
      · intro h i hi; rw [hmem] at hi; exact h i hi
      · intro h i hi; exact h i ((hmem P i (w i)).mpr (by simpa [Equiv.trans_apply] using hi))
    have hrow : (∀ i, meetsWords ((w.trans Fin.revPerm) i) (fun j => (i, j) ∈ P)) ↔
        (∀ i, meetsWords (w i) (fun j => (i, j) ∈ mapP P)) := by
      refine forall_congr' fun i => ?_
      change meetsWords (Fin.revPerm (w i)) (fun j => (i, j) ∈ P) ↔
        meetsWords (w i) (fun j => (i, j) ∈ mapP P)
      have : (fun j => (i, j) ∈ P) = (fun j => (i, Fin.revPerm j) ∈ mapP P) := by
        funext j; exact propext (by rw [hmem, hinv])
      rw [this]; exact meetsWords_rev (w i) (fun j => (i, j) ∈ mapP P)
    have hcol : (∀ j, meetsWords ((w.trans Fin.revPerm).symm j) (fun i => (i, j) ∈ P)) ↔
        (∀ j, meetsWords (w.symm j) (fun i => (i, j) ∈ mapP P)) := by
      constructor
      · intro h j; convert h (Fin.revPerm j) using 1
        · rw [hsymm, hinv]
        · ext i; exact hmem P i j
      · intro h j; rw [hsymm]; convert h (Fin.revPerm j) using 1
        ext i; rw [hmem, hinv]
    rw [hblk, hrow, hcol]
  unfold rookCount
  let e : {P : Finset (Fin 15 × Fin 15) // complete (w.trans Fin.revPerm) P} ≃
      {P : Finset (Fin 15 × Fin 15) // complete w P} :=
    { toFun := fun ⟨P, hP⟩ => ⟨mapP P, (hcomplete P).mp hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨mapP P, (hcomplete (mapP P)).mpr (by rwa [hmap_inv])⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (hmap_inv P)
      right_inv := fun ⟨P, _⟩ => Subtype.ext (hmap_inv P) }
  exact Fintype.card_congr e

private lemma exists_canonical_cut (w : Equiv.Perm (Fin 15)) :
    ∃ w' : Equiv.Perm (Fin 15), rookCount w' = rookCount w ∧
      (∀ i : Fin 15, i.val < 7 → w' i ≠ ⟨7, by decide⟩) ∧
      4 ≤ (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card := by
  have hval : ∀ x : Fin 15, (Fin.revPerm x).val = 14 - x.val := fun x => by
    have hx := x.isLt; change 15 - (x.val + 1) = 14 - x.val; omega
  have hinv : ∀ x : Fin 15, Fin.revPerm (Fin.revPerm x) = x := fun x => by simp [Fin.revPerm]
  have hnot7 : ∃ w₁ : Equiv.Perm (Fin 15), rookCount w₁ = rookCount w ∧
      (∀ i : Fin 15, i.val < 7 → w₁ i ≠ ⟨7, by decide⟩) := by
    by_cases h7 : ∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩
    · exact ⟨w, rfl, h7⟩
    · push Not at h7
      rcases h7 with ⟨j, hj7, hjEq⟩
      refine ⟨Fin.revPerm.trans w, rookCount_revRow w, fun i hi7 hiEq => ?_⟩
      simp only [Equiv.trans_apply] at hiEq
      have hrij : Fin.revPerm i = j := w.injective (hiEq.trans hjEq.symm)
      have hv := congrArg Fin.val hrij
      rw [hval] at hv; omega
  rcases hnot7 with ⟨w₁, hrc1, h7_1⟩
  have hcard_lt : (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w₁.symm j).val < 7)).card +
      (Finset.univ.filter (fun j : Fin 15 => 7 < j.val ∧ (w₁.symm j).val < 7)).card = 7 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w₁.symm j).val < 7))
        (Finset.univ.filter (fun j : Fin 15 => 7 < j.val ∧ (w₁.symm j).val < 7)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion :
        Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w₁.symm j).val < 7) ∪
        Finset.univ.filter (fun j : Fin 15 => 7 < j.val ∧ (w₁.symm j).val < 7) =
        Finset.univ.filter (fun j : Fin 15 => (w₁.symm j).val < 7) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        have hne : j.val ≠ 7 := fun heq => by
          apply h7_1 (w₁.symm j) h
          rw [Equiv.apply_symm_apply]; exact Fin.ext heq
        by_cases hlt : j.val < 7
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨by omega, h⟩
    have hcard7 : (Finset.univ.filter (fun j : Fin 15 => (w₁.symm j).val < 7)).card = 7 := by
      have : (Finset.univ.filter (fun j : Fin 15 => (w₁.symm j).val < 7)).card =
          (Finset.univ.filter (fun i : Fin 15 => i.val < 7)).card :=
        Finset.card_bij (fun j _ => w₁.symm j)
          (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => w₁.symm.injective h)
          (fun i hi => ⟨w₁ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.mp hi).2⟩, Equiv.symm_apply_apply w₁ i⟩)
      rw [this]; decide +kernel
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard7]
  by_cases hs : 4 ≤ (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w₁.symm j).val < 7)).card
  · exact ⟨w₁, hrc1, h7_1, hs⟩
  · refine ⟨w₁.trans Fin.revPerm, (rookCount_revCol w₁).trans hrc1, fun i hi7 hiEq => ?_, ?_⟩
    · simp only [Equiv.trans_apply] at hiEq
      have hwi : w₁ i = ⟨7, by decide⟩ := by
        have := congrArg Fin.revPerm hiEq
        rw [hinv] at this
        have h7rev : Fin.revPerm (⟨7, by decide⟩ : Fin 15) = ⟨7, by decide⟩ := Fin.ext (by rw [hval]; rfl)
        rw [h7rev] at this; exact this
      exact h7_1 i hi7 hwi
    · have hsymm : ∀ j, (w₁.trans Fin.revPerm).symm j = w₁.symm (Fin.revPerm j) := fun j => by
        apply (w₁.trans Fin.revPerm).injective; simp [Equiv.trans_apply]
      have hbij : (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ ((w₁.trans Fin.revPerm).symm j).val < 7)).card =
          (Finset.univ.filter (fun j : Fin 15 => 7 < j.val ∧ (w₁.symm j).val < 7)).card := by
        refine Finset.card_bij (fun j _ => Fin.revPerm j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsymm] at hj ⊢
          exact ⟨by rw [hval]; have := hj.1; omega, hj.2⟩
        · intro a _ b _ hab; exact Fin.revPerm.injective hab
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsymm] at hj ⊢
          exact ⟨Fin.revPerm j, ⟨by rw [hval]; have := hj.1; have := j.isLt; omega, by rw [hinv]; exact hj.2⟩, hinv j⟩
      rw [hbij]; omega

/-- Hypothesis 1: exact witness count and the single canonical cut with s = 7. -/
def H1 : Prop :=
  rookCount witness = 202352501701 ∧
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 7 →
    rookCount w ≤ 202352501701

/-- Hypothesis 2: upper bound on the 49 canonical cuts with s = 6. -/
def H2 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 6 →
    rookCount w ≤ 202352501701

/-- Hypothesis 3: upper bound on the 441 canonical cuts with s = 5. -/
def H3 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 5 →
    rookCount w ≤ 202352501701

/-- Hypothesis 4: upper bound on the 1,225 canonical cuts with s = 4. -/
def H4 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 4 →
    rookCount w ≤ 202352501701

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_max_rook_placements_permutation_grids.main := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, fun w => ?_⟩
  rcases exists_canonical_cut w with ⟨w', hrc, hnot7, hs4⟩
  rw [← hrc]
  have hs7 : (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card ≤ 7 := by
    calc (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card
        ≤ (Finset.univ.filter (fun j : Fin 15 => j.val < 7)).card :=
          Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
      _ = 7 := by decide +kernel
  have : (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card = 4 ∨
         (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card = 5 ∨
         (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card = 6 ∨
         (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w'.symm j).val < 7)).card = 7 := by
    omega
  rcases this with hs | hs | hs | hs
  · exact h4 w' hnot7 hs
  · exact h3 w' hnot7 hs
  · exact h2 w' hnot7 hs
  · exact h1.2 w' hnot7 hs

end OMA.R_max_rook_placements_permutation_grids_R2
