import OMAReductions.R_shuffle_square_two_cuts_R3_H2_R1
import Mathlib

-- Step shuffle-square-two-cuts.R3.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @nlhoahiep for the statement from Grytczuk, Pawlik and Ruciński.
-- Source: https://arxiv.org/abs/2503.22043
-- Credit: @Qwert-ly for the run pairs formulation, informed by @PythonProgrammer77 and @djinyus.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402210
-- Credit: @soyo-seoul for the dominant run reduction and half-turn construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414191

/-!
Double each weight and split the resulting interval in half. Pair points at
the same offset in the two halves. The projected starts give one edge per
run. Distinct subset sums prevent two starts from projecting to one offset.
-/
open Finset
open scoped Classical

namespace HalfTurn
variable {n k : ℕ} {A : Finset (Fin n)} {p : Fin n → Fin k} {y : Fin n → ℕ}

private def key (p : Fin n → Fin k) (i : Fin n) := toLex (p i, i)
private def before (A : Finset (Fin n)) (p : Fin n → Fin k) (i : Fin n) :=
  A.filter fun j => key p j < key p i

private def start (A : Finset (Fin n)) (p : Fin n → Fin k) (y : Fin n → ℕ) (i : Fin n) :=
  2 * ∑ j ∈ before A p i, y j

private def runs (A : Finset (Fin n)) (p : Fin n → Fin k) (y : Fin n → ℕ) (i : Fin n) :=
  Ico (start A p y i) (start A p y i + 2 * y i)

private lemma key_eq {i j : Fin n} (h : key p i = key p j) : i = j :=
  congrArg (fun x => (ofLex x).2) h

private lemma close_le {i : Fin n} (hi : i ∈ A) :
    start A p y i + 2 * y i ≤ 2 * ∑ j ∈ A, y j := by
  have hsub : insert i (before A p i) ⊆ A := insert_subset hi (filter_subset _ _)
  have hs := sum_le_sum_of_subset hsub (f := y)
  rw [sum_insert (by simp [before])] at hs
  unfold start
  omega

private lemma ordered {i j : Fin n} (hi : i ∈ A) (h : key p i < key p j) :
    start A p y i + 2 * y i ≤ start A p y j := by
  have hsub : insert i (before A p i) ⊆ before A p j := by
    refine insert_subset (mem_filter.mpr ⟨hi,h⟩) ?_
    intro x hx
    obtain ⟨hx,hxi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, lt_trans hxi h⟩
  have hs := sum_le_sum_of_subset hsub (f := y)
  rw [sum_insert (by simp [before])] at hs
  unfold start
  omega

private lemma pos_order {i j : Fin n} {x w : ℕ} (_hi : i ∈ A) (hj : j ∈ A)
    (hx : x ∈ runs A p y i) (hw : w ∈ runs A p y j) (h : x ≤ w) :
    key p i ≤ key p j := by
  by_contra! hji
  have hu := ordered (y := y) hj hji
  have := (mem_Ico.mp hx).1
  have := (mem_Ico.mp hw).2
  omega

private lemma pos_eq {i j : Fin n} {x : ℕ} (hi : i ∈ A) (hj : j ∈ A)
    (hx : x ∈ runs A p y i) (hw : x ∈ runs A p y j) : i = j :=
  key_eq (le_antisymm (pos_order hi hj hx hw le_rfl) (pos_order hj hi hw hx le_rfl))

private lemma runs_card (S : Finset (Fin n)) (hs : S ⊆ A) :
    (S.biUnion (runs A p y)).card = 2 * ∑ j ∈ S, y j := by
  have hd : (S : Set (Fin n)).PairwiseDisjoint (runs A p y) := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun _ hx hw => hn (pos_eq (hs hi) (hs hj) hx hw)
  rw [card_biUnion hd, mul_sum]
  simp [runs]

private lemma run_cover (p : Fin n → Fin k) {x : ℕ} (hx : x < 2 * ∑ j ∈ A, y j) :
    ∃ i ∈ A, x ∈ runs A p y i := by
  have h : A.biUnion (runs A p y) = range (2 * ∑ j ∈ A, y j) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
      exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hai).2 (close_le hi))
    · rw [card_range, runs_card A (Subset.refl A)]
  exact mem_biUnion.mp (h.symm ▸ mem_range.mpr hx : x ∈ A.biUnion (runs A p y))

private def project (N a : ℕ) := if a < N then a else a - N

private lemma proj_lt {N a : ℕ} (ha : a < 2*N) : project N a < N := by
  unfold project
  split <;> omega

private lemma proj_ne (hy : ∀ i ∈ A, 0 < y i)
    (sep : ∀ S T : Finset (Fin n), S ⊆ A → T ⊆ A →
      (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T)
    {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) (hij : key p i < key p j) :
    project (∑ l ∈ A, y l) (start A p y i) ≠ project (∑ l ∈ A, y l) (start A p y j) := by
  intro he
  have h1 := ordered (y := y) hi hij
  have h2 := close_le (p := p) (y := y) hj
  have h3 := hy i hi
  have h4 := hy j hj
  have hgap : start A p y j = start A p y i + ∑ l ∈ A, y l := by
    unfold project at he
    split_ifs at he <;> omega
  let D := before A p j \ before A p i
  have hb : before A p i ⊆ before A p j := by
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, h.trans hij⟩
  have hd : D ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have hiD : i ∈ D := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,hij⟩, by simp [before]⟩
  have eq : D = A \ D := by
    apply sep _ _ hd sdiff_subset
    have e₁ := sum_sdiff hb (f := y)
    have e₂ := sum_sdiff hd (f := y)
    unfold start at hgap
    dsimp [D] at e₂ ⊢
    omega
  exact (mem_sdiff.mp (eq ▸ hiD : i ∈ A \ D)).2 hiD

private def flipAt (N x : ℕ) := if x < N then x + N else x - N

private lemma edge_at {N : ℕ} {f g : Fin n → Fin n}
    (hn : N = ∑ i ∈ A, y i)
    (hf : ∀ j ∈ A, f j ∈ A ∧ project N (start A p y j) ∈ runs A p y (f j))
    (hg : ∀ j ∈ A, g j ∈ A ∧ project N (start A p y j) + N ∈ runs A p y (g j))
    {t : ℕ} (ht : t < N) :
    ∃ j ∈ A, t ∈ runs A p y (f j) ∧ t + N ∈ runs A p y (g j) := by
  obtain ⟨a, ha, hta⟩ := run_cover (A := A) (y := y) p (x := t) (by omega)
  obtain ⟨b, hb, htb⟩ := run_cover (A := A) (y := y) p (x := t + N) (by omega)
  have ⟨ha₁,ha₂⟩ := mem_Ico.mp hta
  have ⟨hb₁,hb₂⟩ := mem_Ico.mp htb
  have hit : ∃ j ∈ A, project N (start A p y j) ∈ runs A p y a ∧
      project N (start A p y j) + N ∈ runs A p y b := by
    by_cases h : start A p y b ≤ start A p y a + N
    · refine ⟨a, ha, ?_⟩
      rw [project, if_pos (by omega)]
      exact ⟨mem_Ico.mpr (by omega), mem_Ico.mpr (by omega)⟩
    · refine ⟨b, hb, ?_⟩
      rw [project, if_neg (by omega)]
      exact ⟨mem_Ico.mpr (by omega), mem_Ico.mpr (by omega)⟩
  obtain ⟨j, hj, hfa, hgb⟩ := hit
  refine ⟨j, hj, ?_⟩
  rw [pos_eq (hf j hj).1 ha (hf j hj).2 hfa, pos_eq (hg j hj).1 hb (hg j hj).2 hgb]
  exact ⟨hta, htb⟩

private lemma hall {N : ℕ} {f g : Fin n → Fin n}
    (hn : N = ∑ i ∈ A, y i)
    (hf : ∀ j ∈ A, f j ∈ A ∧ project N (start A p y j) ∈ runs A p y (f j))
    (hg : ∀ j ∈ A, g j ∈ A ∧ project N (start A p y j) + N ∈ runs A p y (g j))
    (S : Finset (Fin n)) (hs : S ⊆ A) :
    (∑ i ∈ S, y i) ≤
      ∑ i ∈ A.filter (fun i => ∃ j ∈ A, (f j ∈ S ∧ g j = i) ∨ (g j ∈ S ∧ f j = i)), y i := by
  let B := A.filter (fun i => ∃ j ∈ A, (f j ∈ S ∧ g j = i) ∨ (g j ∈ S ∧ f j = i))
  have hB : B ⊆ A := filter_subset _ _
  have hl : ∀ x ∈ S.biUnion (runs A p y), x < 2 * N := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    rw [hn]
    exact lt_of_lt_of_le (mem_Ico.mp hx).2 (close_le (hs hi))
  have hh : (S.biUnion (runs A p y)).card ≤ (B.biUnion (runs A p y)).card := by
    apply card_le_card_of_injOn (flipAt N)
    · intro x hx
      have hlt := hl x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      apply mem_biUnion.mpr
      by_cases h : x < N
      · obtain ⟨j,hj,ha,hb⟩ := edge_at hn hf hg h
        have he := pos_eq (hf j hj).1 (hs hi) ha hxi
        refine ⟨g j, mem_filter.mpr ⟨(hg j hj).1, j, hj, Or.inl ⟨he.symm ▸ hi, rfl⟩⟩, ?_⟩
        simpa only [flipAt, if_pos h] using hb
      · obtain ⟨j,hj,ha,hb⟩ := edge_at hn hf hg (t := x - N) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hb
        have he := pos_eq (hg j hj).1 (hs hi) hb hxi
        refine ⟨f j, mem_filter.mpr ⟨(hf j hj).1, j, hj, Or.inr ⟨he.symm ▸ hi, rfl⟩⟩, ?_⟩
        simpa only [flipAt, if_neg h] using ha
    · intro a ha b hb he
      have := hl a ha
      have := hl b hb
      unfold flipAt at he
      split_ifs at he <;> omega
  rw [runs_card S hs, runs_card B hB] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)

private lemma before_iff {i j : Fin n} {x : ℕ} (hi : i ∈ A) (hj : j ∈ A)
    (hx : x ∈ runs A p y j) : j ∈ before A p i ↔ x < start A p y i := by
  refine ⟨fun h => (mem_Ico.mp hx).2.trans_le (ordered hj (mem_filter.mp h).2), fun h => ?_⟩
  apply mem_filter.mpr
  refine ⟨hj, ?_⟩
  rcases lt_trichotomy (key p j) (key p i) with hji | hji | hji
  · exact hji
  · have := (mem_Ico.mp hx).1
    rw [key_eq hji] at this
    omega
  · have := (mem_Ico.mp hx).1
    have := ordered (y := y) hi hji
    omega

private lemma grouped (A B : Finset (Fin n)) (f : Fin n → Fin n) (z : Fin n → ZMod 2) :
    (∑ i ∈ B, ∑ j ∈ A, if f j = i then z j else 0) =
      ∑ j ∈ A, if f j ∈ B then z j else 0 := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_ite_eq B (f j) (fun _ => z j)

private lemma independent {N : ℕ} {f g : Fin n → Fin n} (hy : ∀ i ∈ A, 0 < y i)
    (sep : ∀ S T : Finset (Fin n), S ⊆ A → T ⊆ A →
      (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T)
    (hn : N = ∑ i ∈ A, y i)
    (hf : ∀ j ∈ A, f j ∈ A ∧ project N (start A p y j) ∈ runs A p y (f j))
    (hg : ∀ j ∈ A, g j ∈ A ∧ project N (start A p y j) + N ∈ runs A p y (g j))
    (z : Fin n → ZMod 2)
    (hz : ∀ i ∈ A, (∑ j ∈ A, if f j = i then z j else 0) +
        (∑ j ∈ A, if g j = i then z j else 0) = 0)
    (hs : (∑ j ∈ A, z j) = 0) : ∀ j ∈ A, z j = 0 := by
  let d := fun i => project N (start A p y i)
  have small : ∀ j ∈ A, d j < N := by
    intro j hj
    have := close_le (p := p) (y := y) hj
    have := hy j hj
    exact proj_lt (by omega)
  have pref : ∀ i ∈ A, (∑ j ∈ A, if d j < d i then z j else 0) = 0 := by
    intro i hi
    let B := before A p i
    have h : (∑ j ∈ A, if f j ∈ B then z j else 0) +
        (∑ j ∈ A, if g j ∈ B then z j else 0) = 0 := by
      rw [← grouped, ← grouped, ← sum_add_distrib]
      exact sum_eq_zero fun a ha => hz a (mem_filter.mp ha).1
    rw [← sum_add_distrib] at h
    by_cases hc : start A p y i < N
    · refine Eq.trans (sum_congr rfl ?_) h
      intro j hj
      have e1 : f j ∈ B ↔ d j < d i := by
        rw [before_iff hi (hf j hj).1 (hf j hj).2]
        simp only [d, project, if_pos hc]
      have e2 : g j ∉ B := by
        rw [before_iff hi (hg j hj).1 (hg j hj).2]
        omega
      rw [if_neg e2, add_zero, if_congr e1 rfl rfl]
    · have he : (∑ j ∈ A, if d j < d i then z j else 0) =
          (∑ j ∈ A, if g j ∈ B then z j else 0) := by
        apply sum_congr rfl
        intro j hj
        have e2 : g j ∈ B ↔ d j < d i := by
          rw [before_iff hi (hg j hj).1 (hg j hj).2]
          change d j + N < start A p y i ↔ d j < project N (start A p y i)
          rw [project, if_neg hc]
          omega
        rw [if_congr e2 rfl rfl]
      have hfull : (∑ j ∈ A, if f j ∈ B then z j else 0) = ∑ j ∈ A, z j := by
        apply sum_congr rfl
        intro j hj
        apply if_pos
        rw [before_iff hi (hf j hj).1 (hf j hj).2]
        exact lt_of_lt_of_le (small j hj) (le_of_not_gt hc)
      rw [sum_add_distrib, hfull, hs, zero_add] at h
      exact he.trans h
  by_contra! h
  obtain ⟨j,hj,hzj⟩ := h
  obtain ⟨i, hi, hmax⟩ := exists_max_image (A.filter fun j => z j ≠ 0) d
    ⟨j, mem_filter.mpr ⟨hj,hzj⟩⟩
  obtain ⟨hia, hzi⟩ := mem_filter.mp hi
  have hrest : (∑ a ∈ A with ¬ d a < d i, z a) = z i := by
    apply sum_eq_single_of_mem i (mem_filter.mpr ⟨hia,lt_irrefl _⟩)
    intro b hb hne
    obtain ⟨hb, hbn⟩ := mem_filter.mp hb
    by_contra hbz
    have he := le_antisymm (hmax b (mem_filter.mpr ⟨hb, hbz⟩)) (le_of_not_gt hbn)
    unfold d at he
    rw [hn] at he
    rcases lt_trichotomy (key p b) (key p i) with hbi | hbi | hbi
    · exact proj_ne hy sep hb hia hbi he
    · exact hne (key_eq hbi)
    · exact proj_ne hy sep hia hb hbi he.symm
  have hs' := sum_filter_add_sum_filter_not A (fun a => d a < d i) z
  rw [sum_filter, pref i hia, hrest, hs, zero_add] at hs'
  exact hzi hs'

end HalfTurn

open HalfTurn in
theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R3_H2_R1.H1 := by
  intro n k A p y hy sep
  by_cases hA : A.Nonempty
  · let N := ∑ i ∈ A, y i
    have hN : 0 < N := sum_pos hy hA
    let d := fun i => project N (start A p y i)
    have small : ∀ j ∈ A, d j < N := by
      intro j hj
      have := close_le (p := p) (y := y) hj
      have := hy j hj
      dsimp only [d, N]
      exact proj_lt (by omega)
    obtain ⟨b, _⟩ := hA
    let pick : ℕ → Fin n := fun x =>
      if h : x < 2*N then (run_cover (A := A) (y := y) p h).choose else b
    have hpick : ∀ x, x < 2*N → pick x ∈ A ∧ x ∈ runs A p y (pick x) := by
      intro x h
      simp only [pick, dif_pos h]
      exact (run_cover (A := A) (y := y) p h).choose_spec
    let f := fun j => pick (d j)
    let g := fun j => pick (d j + N)
    have hf : ∀ j ∈ A, f j ∈ A ∧ d j ∈ runs A p y (f j) :=
      fun j hj => hpick (d j) (by have := small j hj; omega)
    have hg : ∀ j ∈ A, g j ∈ A ∧ d j + N ∈ runs A p y (g j) :=
      fun j hj => hpick (d j + N) (by have := small j hj; omega)
    have hmon : ∀ x w, x < 2*N → w < 2*N → x ≤ w → p (pick x) ≤ p (pick w) := by
      intro x w hx hw h
      exact Prod.Lex.monotone_fst _ _ (pos_order (hpick x hx).1 (hpick w hw).1
        (hpick x hx).2 (hpick w hw).2 h)
    refine ⟨f, g, (p (pick N)).val, ?_, ?_, hall rfl hf hg, independent hy sep rfl hf hg⟩
    · intro j hj
      have hd := small j hj
      refine ⟨(hf j hj).1, (hg j hj).1, ?_, ?_⟩
      · exact hmon (d j) N (by omega) (by omega) hd.le
      · exact hmon N (d j + N) (by omega) (by omega) (by omega)
    · intro j hj l hl
      have h1 := small j hj
      have h2 := small l hl
      rcases le_total (d j) (d l) with h | h
      · exact Or.inl ⟨hmon (d j) (d l) (by omega) (by omega) h,
          hmon (d j + N) (d l + N) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨hmon (d l) (d j) (by omega) (by omega) h,
          hmon (d l + N) (d j + N) (by omega) (by omega) (by omega)⟩
  · rw [not_nonempty_iff_eq_empty.mp hA]
    exact ⟨id, id, 0, by simp⟩
