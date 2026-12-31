import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H3_R2_H2_R1

-- Step arxiv-2607.23004.R1.H4.R1.H3.R2.H2.R1.H1
-- Credit: @ogawa-tdu

/-!
Based on the earlier covered-pair proof by @ogawa-tdu for arxiv-2607.23004.R1.H4.R1.H3.R2.H1
https://github.com/lefttosolve2/open-math-agents/commit/0334b9b323c607bad27b4a8cbef8873ca44d4746
and the short-intersection rank argument of Alp Albayrak, cited below.
For the balanced partition technique see Bhattacharya, Ganguly, Shao and
Zhao, Theorem 2.4, https://arxiv.org/abs/1605.02994. The incidence weights
below account for nested traces and certain incomparable long traces.
-/

section
/-
Derived from Alp Albayrak, Erdos272_ShortIntersection_RankBound.lean,
version 5, 17 December 2026, doi:10.5281/zenodo.25345599
https://zenodo.org/records/25345599 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Ported to the Left to Solve imports, with changes to visibility, indexing,
kernel hypotheses and window argument by ogawa-tdu with Codex.
-/

open Finset

open scoped Classical

namespace Erdos272ShortInt

noncomputable section

/-! ### 1. Core Definitions -/

/-- Nonempty finite arithmetic progression in `ℤ`. -/
def IsAP (S : Finset ℤ) : Prop :=
  S.Nonempty ∧ ∃ (a : ℤ) (d : ℕ), 0 < d ∧
    S = (Finset.range S.card).image (fun k : ℕ => a + (k : ℤ) * (d : ℤ))

/-- Pairwise AP-intersecting (legal) family of nonempty finite subsets of `ℤ`. -/
def IsLegal (F : Finset (Finset ℤ)) : Prop :=
  (∀ A ∈ F, A.Nonempty) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → IsAP (A ∩ B))

/-- Star-free (`⋂_{A ∈ F} A = ∅`, or `F = ∅`) family over `ℤ`. -/
def IsStarFree (F : Finset (Finset ℤ)) : Prop :=
  F = ∅ ∨ ∀ c : ℤ, ∃ B ∈ F, c ∉ B

/-- Covered unordered pairs `U(F)`. -/
def coveredPairs (F : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  F.biUnion (fun A => A.powersetCard 2)

lemma mem_coveredPairs {F : Finset (Finset ℤ)} {p : Finset ℤ} :
    p ∈ coveredPairs F ↔ ∃ A ∈ F, p ⊆ A ∧ p.card = 2 := by
  simp [coveredPairs, mem_powersetCard]

/-- Deficiency `def(F) = |F| - |U(F)|`. -/
def deficiency (F : Finset (Finset ℤ)) : ℤ :=
  (F.card : ℤ) - ((coveredPairs F).card : ℤ)

/-- Union of all members of `F`. -/
def famUnion (F : Finset (Finset ℤ)) : Finset ℤ := F.biUnion id

/-- Star shadow `X_c(F) = ⋃_{c ∈ A ∈ F} (A \ {c})`. -/
def starShadow (F : Finset (Finset ℤ)) (c : ℤ) : Finset ℤ :=
  (F.filter (fun A => c ∈ A)).biUnion (fun A => A.erase c)

/-- Punctured 5-AP window `W_d(c) = {c - 2d, c - d, c + d, c + 2d}`. -/
def puncturedWindow (c : ℤ) (d : ℕ) : Finset ℤ :=
  {c - 2 * (d : ℤ), c - (d : ℤ), c + (d : ℤ), c + 2 * (d : ℤ)}

/-- Full 5-AP window `W(c, d) = {c - 2d, c - d, c, c + d, c + 2d}`. -/
def fullWindow (c : ℤ) (d : ℕ) : Finset ℤ :=
  insert c (puncturedWindow c d)

/-- Active window steps `d ≥ 1` whose full 5-AP window `W(c, d)` belongs to `F`. -/
def activeWindowSteps (F : Finset (Finset ℤ)) (c : ℤ) : Finset ℕ :=
  ((starShadow F c).image (fun z => (z - c).natAbs)).filter
    (fun d => 0 < d ∧ fullWindow c d ∈ F)

lemma mem_activeWindowSteps {F : Finset (Finset ℤ)} {c : ℤ} {d : ℕ} :
    d ∈ activeWindowSteps F c ↔ 0 < d ∧ fullWindow c d ∈ F := by
  simp only [activeWindowSteps, mem_filter, mem_image]
  constructor
  · exact fun h => h.2
  · rintro ⟨hd, hmem⟩
    refine ⟨⟨c + (d : ℤ), ?_, ?_⟩, hd, hmem⟩
    · refine mem_biUnion.mpr ⟨fullWindow c d, ?_, ?_⟩
      · exact mem_filter.mpr ⟨hmem, by simp [fullWindow]⟩
      · refine mem_erase.mpr ⟨by omega, ?_⟩
        simp [fullWindow, puncturedWindow]
    · have hsub : (c + (d : ℤ)) - c = (d : ℤ) := by omega
      rw [hsub]
      exact Int.natAbs_natCast d

/-! ### 2. Lightweight `Finset.fold` Summation Engine (`sumZ` and `sumN`) -/

def sumZ {α : Type*} (S : Finset α) (f : α → ℤ) : ℤ :=
  Finset.fold (· + ·) (0 : ℤ) f S

def sumN {α : Type*} (S : Finset α) (f : α → ℕ) : ℕ :=
  Finset.fold (· + ·) 0 f S

lemma sumZ_empty {α : Type*} (f : α → ℤ) : sumZ (∅ : Finset α) f = 0 :=
  Finset.fold_empty

lemma sumZ_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) (f : α → ℤ) :
    sumZ (insert a s) f = f a + sumZ s f :=
  Finset.fold_insert ha

lemma sumZ_singleton {α : Type*} (a : α) (f : α → ℤ) :
    sumZ ({a} : Finset α) f = f a := by
  unfold sumZ; rw [Finset.fold_singleton]; omega

lemma sumZ_congr {α : Type*} {S : Finset α} {f g : α → ℤ}
    (h : ∀ x ∈ S, f x = g x) : sumZ S f = sumZ S g := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [sumZ_insert ha, sumZ_insert ha, h a (mem_insert_self a s),
        ih (fun x hx => h x (mem_insert_of_mem hx))]

lemma sumZ_zero {α : Type*} (S : Finset α) : sumZ S (fun _ => (0 : ℤ)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih => rw [sumZ_insert ha, ih]; omega

lemma sumZ_eq_zero {α : Type*} {S : Finset α} {f : α → ℤ}
    (h : ∀ x ∈ S, f x = 0) : sumZ S f = 0 := by
  rw [sumZ_congr h, sumZ_zero]

lemma sumZ_add {α : Type*} (S : Finset α) (f g : α → ℤ) :
    sumZ S (fun x => f x + g x) = sumZ S f + sumZ S g := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [sumZ_insert ha, sumZ_insert ha, sumZ_insert ha, ih]; omega

lemma sumZ_sub {α : Type*} (S : Finset α) (f g : α → ℤ) :
    sumZ S (fun x => f x - g x) = sumZ S f - sumZ S g := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [sumZ_insert ha, sumZ_insert ha, sumZ_insert ha, ih]; omega

lemma sumZ_mul_left {α : Type*} (c : ℤ) (S : Finset α) (f : α → ℤ) :
    sumZ S (fun x => c * f x) = c * sumZ S f := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [sumZ_insert ha, sumZ_insert ha, ih, Int.mul_add]

lemma sumZ_mul_right {α : Type*} (S : Finset α) (f : α → ℤ) (c : ℤ) :
    sumZ S (fun x => f x * c) = sumZ S f * c := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [sumZ_insert ha, sumZ_insert ha, ih, Int.add_mul]

lemma sumZ_const {α : Type*} (S : Finset α) (c : ℤ) :
    sumZ S (fun _ => c) = (S.card : ℤ) * c := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    have hc : ((insert a s).card : ℤ) = (s.card : ℤ) + 1 := by
      rw [card_insert_of_notMem ha]; omega
    rw [sumZ_insert ha, ih, hc, Int.add_mul, Int.one_mul]; omega

lemma sumZ_filter {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℤ) :
    sumZ (S.filter P) f = sumZ S (fun x => if P x then f x else 0) := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [filter_insert]
    split_ifs with hPa
    · have ha_filt : a ∉ s.filter P := fun h => ha (mem_filter.mp h).1
      rw [sumZ_insert ha_filt, sumZ_insert ha, ih]; simp [hPa]
    · rw [sumZ_insert ha, ih]; simp [hPa]

lemma sumZ_comm {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℤ) :
    sumZ S (fun x => sumZ T (fun y => f x y)) = sumZ T (fun y => sumZ S (fun x => f x y)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sumZ_empty]; symm; exact sumZ_eq_zero (fun _ _ => sumZ_empty _)
  | @insert a s ha ih =>
    rw [sumZ_insert ha, ih, ← sumZ_add]
    exact sumZ_congr (fun y _ => (sumZ_insert ha (fun x => f x y)).symm)

lemma sumZ_image {α β : Type*} [DecidableEq β] {S : Finset α} {g : α → β}
    (hinj : Set.InjOn g (↑S : Set α)) (f : β → ℤ) :
    sumZ (S.image g) f = sumZ S (fun x => f (g x)) := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    have hinj_s : Set.InjOn g (↑s : Set α) :=
      hinj.mono (by intro z hz; exact mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hz)))
    have hga : g a ∉ s.image g := by
      intro hmem
      rcases mem_image.mp hmem with ⟨b, hbs, hgb⟩
      have hab : b = a := hinj (mem_coe.mpr (mem_insert_of_mem hbs))
        (mem_coe.mpr (mem_insert_self a s)) hgb
      exact ha (hab ▸ hbs)
    rw [image_insert, sumZ_insert hga, sumZ_insert ha, ih hinj_s]

lemma sumZ_subset {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hsub : S₁ ⊆ S₂) {f : α → ℤ} (hzero : ∀ x ∈ S₂, x ∉ S₁ → f x = 0) :
    sumZ S₁ f = sumZ S₂ f := by
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty =>
    have h1 : S₁ = ∅ := subset_empty.mp hsub
    subst h1; rfl
  | @insert a s ha ih =>
    by_cases ha1 : a ∈ S₁
    · have hsub' : S₁.erase a ⊆ s := by
        intro x hx
        rcases mem_erase.mp hx with ⟨hne, hx1⟩
        rcases mem_insert.mp (hsub hx1) with rfl | hxs
        · exact False.elim (hne rfl)
        · exact hxs
      have h1_ins : S₁ = insert a (S₁.erase a) := (insert_erase ha1).symm
      conv_lhs => rw [h1_ins]
      rw [sumZ_insert (notMem_erase a S₁), sumZ_insert ha]
      rw [ih hsub' (fun x hxs hnot => hzero x (mem_insert_of_mem hxs)
        (fun hx1 => hnot (mem_erase.mpr ⟨fun h => ha (h ▸ hxs), hx1⟩)))]
    · have hsub' : S₁ ⊆ s := by
        intro x hx1
        rcases mem_insert.mp (hsub hx1) with rfl | hxs
        · exact False.elim (ha1 hx1)
        · exact hxs
      rw [sumZ_insert ha, hzero a (mem_insert_self a s) ha1, Int.zero_add]
      exact ih hsub' (fun x hxs hnot => hzero x (mem_insert_of_mem hxs) hnot)

lemma sumZ_nonneg {α : Type*} {S : Finset α} {f : α → ℤ}
    (h : ∀ x ∈ S, 0 ≤ f x) : 0 ≤ sumZ S f := by
  induction S using Finset.induction_on with
  | empty => simp [sumZ_empty]
  | @insert a s ha ih =>
    rw [sumZ_insert ha]
    have h1 := h a (mem_insert_self a s)
    have h2 := ih (fun x hx => h x (mem_insert_of_mem hx))
    omega

lemma sumZ_nonneg_eq_zero {α : Type*} {S : Finset α} {f : α → ℤ}
    (hnn : ∀ x ∈ S, 0 ≤ f x) (h0 : sumZ S f = 0) : ∀ x ∈ S, f x = 0 := by
  induction S using Finset.induction_on with
  | empty => intro x hx; exact False.elim (notMem_empty x hx)
  | @insert a s ha ih =>
    rw [sumZ_insert ha] at h0
    have h1 := hnn a (mem_insert_self a s)
    have h2 := sumZ_nonneg (fun y hy => hnn y (mem_insert_of_mem hy))
    have ha0 : f a = 0 := by omega
    have hs0 : sumZ s f = 0 := by omega
    intro x hx
    rcases mem_insert.mp hx with rfl | hxs
    · exact ha0
    · exact ih (fun y hy => hnn y (mem_insert_of_mem hy)) hs0 x hxs

lemma range_succ_eq_insert (n : ℕ) :
    Finset.range (n + 1) = insert n (Finset.range n) := by
  ext k; simp only [mem_range, mem_insert]; omega

lemma sumZ_range_succ (n : ℕ) (f : ℕ → ℤ) :
    sumZ (Finset.range (n + 1)) f = sumZ (Finset.range n) f + f n := by
  rw [range_succ_eq_insert n, sumZ_insert (by simp)]; omega

lemma sumN_empty {α : Type*} (f : α → ℕ) : sumN (∅ : Finset α) f = 0 :=
  Finset.fold_empty

lemma sumN_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) (f : α → ℕ) :
    sumN (insert a s) f = f a + sumN s f :=
  Finset.fold_insert ha

lemma sumN_congr {α : Type*} {S : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ S, f x = g x) : sumN S f = sumN S g := by
  induction S using Finset.induction_on with
  | empty => simp [sumN_empty]
  | @insert a s ha ih =>
    rw [sumN_insert ha, sumN_insert ha, h a (mem_insert_self a s),
        ih (fun x hx => h x (mem_insert_of_mem hx))]

lemma sumN_add {α : Type*} (S : Finset α) (f g : α → ℕ) :
    sumN S (fun x => f x + g x) = sumN S f + sumN S g := by
  induction S using Finset.induction_on with
  | empty => simp [sumN_empty]
  | @insert a s ha ih =>
    rw [sumN_insert ha, sumN_insert ha, sumN_insert ha, ih]; omega

lemma sumN_const_one {α : Type*} (S : Finset α) :
    sumN S (fun _ => 1) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [sumN_empty]
  | @insert a s ha ih =>
    rw [sumN_insert ha, card_insert_of_notMem ha, ih]; omega

lemma sumN_image {α β : Type*} [DecidableEq β] {S : Finset α} {g : α → β}
    (hinj : Set.InjOn g (↑S : Set α)) (f : β → ℕ) :
    sumN (S.image g) f = sumN S (fun x => f (g x)) := by
  induction S using Finset.induction_on with
  | empty => simp [sumN_empty]
  | @insert a s ha ih =>
    have hinj_s : Set.InjOn g (↑s : Set α) :=
      hinj.mono (by intro z hz; exact mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hz)))
    have hga : g a ∉ s.image g := by
      intro hmem
      rcases mem_image.mp hmem with ⟨b, hbs, hgb⟩
      have hab : b = a := hinj (mem_coe.mpr (mem_insert_of_mem hbs))
        (mem_coe.mpr (mem_insert_self a s)) hgb
      exact ha (hab ▸ hbs)
    rw [image_insert, sumN_insert hga, sumN_insert ha, ih hinj_s]

lemma sumN_le_sumN {α : Type*} (S : Finset α) {f g : α → ℕ}
    (h : ∀ x ∈ S, f x ≤ g x) : sumN S f ≤ sumN S g := by
  induction S using Finset.induction_on with
  | empty => simp [sumN_empty]
  | @insert a s ha ih =>
    rw [sumN_insert ha, sumN_insert ha]
    have h1 := h a (mem_insert_self a s)
    have h2 := ih (fun x hx => h x (mem_insert_of_mem hx))
    omega

lemma sumN_eq_iff {α : Type*} (S : Finset α) {f g : α → ℕ}
    (h : ∀ x ∈ S, f x ≤ g x) (heq : sumN S f = sumN S g) : ∀ x ∈ S, f x = g x := by
  induction S using Finset.induction_on with
  | empty => intro x hx; exact False.elim (notMem_empty x hx)
  | @insert a s ha ih =>
    rw [sumN_insert ha, sumN_insert ha] at heq
    have h1 := h a (mem_insert_self a s)
    have h2 := sumN_le_sumN s (fun x hx => h x (mem_insert_of_mem hx))
    have ha_eq : f a = g a := by omega
    have hs_eq : sumN s f = sumN s g := by omega
    intro x hx
    rcases mem_insert.mp hx with rfl | hxs
    · exact ha_eq
    · exact ih (fun y hy => h y (mem_insert_of_mem hy)) hs_eq x hxs

lemma sumN_range_succ (n : ℕ) (f : ℕ → ℕ) :
    sumN (Finset.range (n + 1)) f = sumN (Finset.range n) f + f n := by
  rw [range_succ_eq_insert n, sumN_insert (by simp)]; omega

lemma sumN_range_succ' (n : ℕ) (f : ℕ → ℕ) :
    sumN (Finset.range (n + 1)) f = sumN (Finset.range n) (fun i => f (i + 1)) + f 0 := by
  induction n with
  | zero =>
    have hr1 : Finset.range 1 = {0} := by ext k; simp only [mem_range, mem_singleton]; omega
    have hs1 : sumN ({0} : Finset ℕ) f = f 0 := by unfold sumN; rw [Finset.fold_singleton]; omega
    rw [hr1, hs1, Finset.range_zero, sumN_empty]; omega
  | succ k ih =>
    rw [sumN_range_succ (k + 1), ih, sumN_range_succ k (fun i => f (i + 1))]; omega

lemma card_biUnion_sumN {α β : Type*} [DecidableEq β] {S : Finset α} {t : α → Finset β}
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (t x) (t y)) :
    (S.biUnion t).card = sumN S (fun x => (t x).card) := by
  induction S using Finset.induction_on with
  | empty => simp [sumN_empty]
  | @insert a s ha ih =>
    have hd_a : Disjoint (t a) (s.biUnion t) := by
      rw [disjoint_biUnion_right]
      intro b hb
      exact hd a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hd_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (t x) (t y) :=
      fun x hx y hy hne => hd x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne
    rw [biUnion_insert, card_union_of_disjoint hd_a, sumN_insert ha, ih hd_s]

/-! ### 3. Punctured 5-AP Window Bound (`Theorem 1`) & Radius-3 Star-Locking (`Theorem 2`) -/

lemma puncturedWindow_card (c : ℤ) {d : ℕ} (hd : 0 < d) :
    (puncturedWindow c d).card = 4 := by
  unfold puncturedWindow
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp; omega
  · simp; omega
  · simp; omega

/-- **Theorem 1:** No arithmetic progression inside `{c - 2d, c - d, c + d, c + 2d}` (`d > 0`) can have size `≥ 3`. -/
theorem ap_subset_puncturedWindow_card_le_two {c : ℤ} {d : ℕ} (hd : 0 < d)
    {P : Finset ℤ} (hsub : P ⊆ puncturedWindow c d) (hap : IsAP P) :
    P.card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ P.card := by omega
  rcases hap with ⟨_, a, s, hs, hPeq⟩
  have hmem : ∀ k : ℕ, k < 3 → a + (k : ℤ) * (s : ℤ) ∈ puncturedWindow c d := by
    intro k hk; apply hsub; rw [hPeq]
    exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
  have h0 := hmem 0 (by omega)
  have h1 := hmem 1 (by omega)
  have h2 := hmem 2 (by omega)
  simp only [puncturedWindow, mem_insert, mem_singleton] at h0 h1 h2
  have hmax2 : a + 2 * (s : ℤ) ≤ c + 2 * (d : ℤ) := by
    rcases h2 with h2 | h2 | h2 | h2 <;> omega
  rcases h0 with h0 | h0 | h0 | h0
  · have hs1 : (s : ℤ) = (d : ℤ) := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    rcases h2 with h2 | h2 | h2 | h2 <;> omega
  · have hs1 : (s : ℤ) = (d : ℤ) := by rcases h1 with h1 | h1 | h1 | h1 <;> omega
    rcases h2 with h2 | h2 | h2 | h2 <;> omega
  · rcases h1 with h1 | h1 | h1 | h1 <;> omega
  · rcases h1 with h1 | h1 | h1 | h1 <;> omega

/-! ### 4. Fraction-Free Integer Homogeneous Linear System Kernel Lemma (`Theorem 3`) -/

/-- **Theorem 3:** Over `ℤ`, every homogeneous linear system with strictly fewer equations
than unknowns (`m < n`) has a nontrivial integer solution `x : ℕ → ℤ` supported on `0 .. n - 1`. -/
theorem homogeneous_int_system_nontrivial :
    ∀ {m n : ℕ}, m < n → ∀ (A : ℕ → ℕ → ℤ),
      ∃ x : ℕ → ℤ, (∃ j < n, x j ≠ 0) ∧
        ∀ i < m, sumZ (Finset.range n) (fun j => A i j * x j) = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn _
    refine ⟨fun j => if j = 0 then 1 else 0, ⟨0, hn, by simp⟩, ?_⟩
    intro i hi; omega
  | succ m ih =>
    intro n hn A
    rcases (⟨n - 1, by omega⟩ : ∃ k : ℕ, n = k + 1) with ⟨k, rfl⟩
    have hmk : m < k := by omega
    by_cases hall0 : ∀ j < k + 1, A 0 j = 0
    · let A' : ℕ → ℕ → ℤ := fun i j => A (i + 1) j
      rcases ih (Nat.lt_succ_of_lt hmk) A' with ⟨x, hnz, hsol⟩
      refine ⟨x, hnz, ?_⟩
      intro i hi
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · refine sumZ_eq_zero (fun j hj => ?_)
        rw [hall0 j (mem_range.mp hj), Int.zero_mul]
      · rcases (⟨i - 1, by omega⟩ : ∃ i', i = i' + 1) with ⟨i', rfl⟩
        exact hsol i' (by omega)
    · have hex : ∃ p < k + 1, A 0 p ≠ 0 := by
        by_contra hno; apply hall0; intro j hj; by_contra hnz; exact hno ⟨j, hj, hnz⟩
      rcases hex with ⟨p, hp_lt, hp_nz⟩
      let sw : ℕ → ℕ := fun j => if j = k then p else if j = p then k else j
      have hsw_invol : ∀ j, sw (sw j) = j := by
        intro j; dsimp only [sw]
        by_cases h1 : j = k
        · rw [h1]; by_cases hpk : p = k <;> simp [hpk]
        · by_cases h2 : j = p
          · rw [h2]; simp
          · simp [h1, h2]
      have hsw_lt : ∀ j < k + 1, sw j < k + 1 := by
        intro j hj; dsimp only [sw]; split_ifs <;> omega
      let B : ℕ → ℕ → ℤ := fun i j => A i (sw j)
      have hBk : B 0 k ≠ 0 := by dsimp only [B, sw]; simp [hp_nz]
      let B' : ℕ → ℕ → ℤ := fun i j => B 0 k * B (i + 1) j - B (i + 1) k * B 0 j
      rcases ih hmk B' with ⟨y, ⟨j0, hj0_lt, hy_nz⟩, hysol⟩
      let S0 : ℤ := sumZ (Finset.range k) (fun j => B 0 j * y j)
      let z : ℕ → ℤ := fun j => if j = k then -S0 else B 0 k * y j
      have hz_nz : z j0 ≠ 0 := by
        have hnek : j0 ≠ k := by omega
        dsimp only [z]; simp only [hnek, ↓reduceIte]
        intro hmul0
        rcases Int.mul_eq_zero.mp hmul0 with h1 | h2
        · exact hBk h1
        · exact hy_nz h2
      have hz_sol : ∀ i < m + 1, sumZ (Finset.range (k + 1)) (fun j => B i j * z j) = 0 := by
        intro i hi
        rw [sumZ_range_succ]
        have hzk : z k = -S0 := by dsimp only [z]; simp
        have hsum_cast : sumZ (Finset.range k) (fun j => B i j * z j) =
            sumZ (Finset.range k) (fun j => B i j * (B 0 k * y j)) := by
          refine sumZ_congr (fun j hj => ?_)
          have hnek : j ≠ k := by rw [mem_range] at hj; omega
          dsimp only [z]; simp [hnek]
        rw [hzk, hsum_cast]
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
        · have hpull : sumZ (Finset.range k) (fun j => B 0 j * (B 0 k * y j)) = B 0 k * S0 := by
            dsimp only [S0]
            rw [← sumZ_mul_left]
            refine sumZ_congr (fun j _ => ?_)
            rw [← Int.mul_assoc, Int.mul_comm (B 0 j) (B 0 k), Int.mul_assoc]
          rw [hpull, Int.mul_neg]; omega
        · rcases (⟨i - 1, by omega⟩ : ∃ i', i = i' + 1) with ⟨i', rfl⟩
          have hi' := hysol i' (by omega)
          dsimp only [B'] at hi'
          have hterm_eq : ∀ j ∈ Finset.range k,
              (B 0 k * B (i' + 1) j - B (i' + 1) k * B 0 j) * y j =
              B (i' + 1) j * (B 0 k * y j) - B (i' + 1) k * (B 0 j * y j) := by
            intro j _
            rw [Int.sub_mul, Int.mul_comm (B 0 k) (B (i' + 1) j), Int.mul_assoc, Int.mul_assoc]
          rw [sumZ_congr hterm_eq, sumZ_sub, sumZ_mul_left] at hi'
          dsimp only [S0]
          rw [Int.mul_neg]
          omega
      let x : ℕ → ℤ := fun j => z (sw j)
      refine ⟨x, ⟨sw j0, hsw_lt j0 (by omega), ?_⟩, ?_⟩
      · dsimp only [x]; rw [hsw_invol]; exact hz_nz
      · intro i hi
        have himg_sw : (Finset.range (k + 1)).image sw = Finset.range (k + 1) := by
          ext j; simp only [mem_image, mem_range]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hsw_lt u hu
          · intro hj; exact ⟨sw j, hsw_lt j hj, hsw_invol j⟩
        have hinj_sw : Set.InjOn sw (↑(Finset.range (k + 1)) : Set ℕ) := by
          intro j1 _ j2 _ heq
          have h2 := congrArg sw heq
          rwa [hsw_invol, hsw_invol] at h2
        have hbij : sumZ (Finset.range (k + 1)) (fun j => A i j * x j) =
            sumZ (Finset.range (k + 1)) (fun j => B i j * z j) := by
          conv_lhs => rw [← himg_sw]
          rw [sumZ_image hinj_sw]
          refine sumZ_congr (fun j _ => ?_)
          dsimp only [B, x]; rw [hsw_invol]
        rw [hbij, hz_sol i hi]

/-! ### 5. Unconditional `f4Z ≥ 0` (`Lemma B`), `|S| ≥ 6 ⟹ f4Z ≥ 1`, & Zero-Locus (`Theorems 4–6`) -/

def IsAP3Z (T : Finset ℤ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ T = {a, a + (d : ℤ), a + 2 * (d : ℤ)}

def IsAP4Z (Q : Finset ℤ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ Q = {a, a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ)}

def ap3SubsetsZ (S : Finset ℤ) : Finset (Finset ℤ) :=
  (S.powersetCard 3).filter IsAP3Z

def ap4SubsetsZ (S : Finset ℤ) : Finset (Finset ℤ) :=
  (S.powersetCard 4).filter IsAP4Z

def f4Z (S : Finset ℤ) : ℤ :=
  1 - (S.card : ℤ) + ((S.powersetCard 2).card : ℤ) - ((ap3SubsetsZ S).card : ℤ) - ((ap4SubsetsZ S).card : ℤ)

def gBound (m : ℕ) : ℕ :=
  sumN (Finset.range m) (fun i => min i (m - 1 - i))

lemma gBound_step_two (m : ℕ) : gBound (m + 2) = gBound m + m := by
  unfold gBound
  rw [sumN_range_succ' (m + 1)]
  have hz0 : min 0 (m + 2 - 1 - 0) = 0 := by omega
  rw [hz0, Nat.add_zero, sumN_range_succ m]
  have hlast : min (m + 1) (m + 2 - 1 - (m + 1)) = 0 := by omega
  rw [hlast, Nat.add_zero]
  have h1 : ∀ i ∈ Finset.range m,
      min (i + 1) (m + 2 - 1 - (i + 1)) = min i (m - 1 - i) + 1 := by
    intro i hi; rw [mem_range] at hi; omega
  rw [sumN_congr h1, sumN_add, sumN_const_one, card_range]

lemma gBound_zero : gBound 0 = 0 := by
  unfold gBound; rw [Finset.range_zero, sumN_empty]

lemma gBound_one : gBound 1 = 0 := by
  unfold gBound; rw [sumN_range_succ 0, Finset.range_zero, sumN_empty]; omega

lemma two_mul_gBound_pair (n : ℕ) (hn : 1 ≤ n) :
    2 * (gBound n + gBound (n - 1)) = (n - 1) * (n - 2) := by
  rcases (⟨n - 1, by omega⟩ : ∃ k, n = k + 1) with ⟨k, rfl⟩
  clear hn
  have hgoal : 2 * (gBound (k + 1) + gBound k) = k * (k - 1) := by
    induction k with
    | zero => rw [gBound_one, gBound_zero]
    | succ k ih =>
      have hstep : gBound (k + 2) = gBound k + k := gBound_step_two k
      rw [Nat.add_sub_cancel, hstep]
      have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ t =>
          simp only [Nat.add_sub_cancel]
          have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * (t + 1) + 1 * (t + 1) := Nat.add_mul (t + 1) 1 (t + 1)
          have h2 : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) * 1 := Nat.mul_add (t + 1) t 1
          omega
      omega
  have hs1 : k + 1 - 1 = k := by omega
  have hs2 : k + 1 - 2 = k - 1 := by omega
  rw [hs1, hs2]; exact hgoal

def ltCount (S : Finset ℤ) (y : ℤ) : ℕ :=
  (S.filter (fun z => z < y)).card

lemma ltCount_injOn (S : Finset ℤ) :
    Set.InjOn (ltCount S) (↑S : Set ℤ) := by
  intro x hx y hy heq
  rw [mem_coe] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hsub : S.filter (fun z => z < x) ⊂ S.filter (fun z => z < y) := by
      rw [ssubset_iff_subset_ne]
      refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hxy⟩, ?_⟩
      intro hEq
      have hx_in : x ∈ S.filter (fun z => z < y) := mem_filter.mpr ⟨hx, hxy⟩
      rw [← hEq, mem_filter] at hx_in
      exact lt_irrefl x hx_in.2
    have hlt := card_lt_card hsub
    dsimp only [ltCount] at heq; omega
  · have hsub : S.filter (fun z => z < y) ⊂ S.filter (fun z => z < x) := by
      rw [ssubset_iff_subset_ne]
      refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hyx⟩, ?_⟩
      intro hEq
      have hy_in : y ∈ S.filter (fun z => z < x) := mem_filter.mpr ⟨hy, hyx⟩
      rw [← hEq, mem_filter] at hy_in
      exact lt_irrefl y hy_in.2
    have hlt := card_lt_card hsub
    dsimp only [ltCount] at heq; omega

lemma ltCount_lt_card {S : Finset ℤ} {y : ℤ} (hy : y ∈ S) :
    ltCount S y < S.card := by
  refine card_lt_card ?_
  rw [ssubset_iff_subset_ne]
  refine ⟨filter_subset _ S, ?_⟩
  intro hEq
  have hy_in : y ∈ S.filter (fun z => z < y) := by rw [hEq]; exact hy
  exact lt_irrefl y (mem_filter.mp hy_in).2

lemma ltCount_image_eq_range (S : Finset ℤ) :
    S.image (ltCount S) = Finset.range S.card := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    rcases mem_image.mp hk with ⟨y, hy, rfl⟩
    exact mem_range.mpr (ltCount_lt_card hy)
  · rw [card_range, card_image_of_injOn (ltCount_injOn S)]

lemma gtCount_eq (S : Finset ℤ) {y : ℤ} (hy : y ∈ S) :
    (S.filter (fun z => y < z)).card = S.card - 1 - ltCount S y := by
  have hpart : S = insert y (S.filter (fun z => z < y) ∪ S.filter (fun z => y < z)) := by
    ext z; simp only [mem_insert, mem_union, mem_filter]
    constructor
    · intro hz
      rcases lt_trichotomy z y with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hz, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hz, hgt⟩)
    · rintro (rfl | ⟨hz, _⟩ | ⟨hz, _⟩) <;> assumption
  have hy_not : y ∉ S.filter (fun z => z < y) ∪ S.filter (fun z => y < z) := by simp
  have hdisj : Disjoint (S.filter (fun z => z < y)) (S.filter (fun z => y < z)) := by
    rw [disjoint_left]; intro z h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hc : S.card = 1 + (ltCount S y + (S.filter (fun z => y < z)).card) := by
    conv_lhs => rw [hpart]
    rw [card_insert_of_notMem hy_not, card_union_of_disjoint hdisj]
    dsimp only [ltCount]; omega
  omega

def L3Set (S : Finset ℤ) (y : ℤ) : Finset ℤ :=
  (S.filter (fun x => x < y)).filter (fun x => 2 * y - x ∈ S)

def L4Set (S : Finset ℤ) (y : ℤ) : Finset ℤ :=
  (S.filter (fun x => x < y)).filter (fun x => 2 * y - x ∈ S ∧ 3 * y - 2 * x ∈ S)

lemma ap3SubsetsZ_card_eq_sum_L3 (S : Finset ℤ) :
    (ap3SubsetsZ S).card = sumN S (fun y => (L3Set S y).card) := by
  let pairs := S.biUnion (fun y => (L3Set S y).image (fun x => (x, y)))
  have hdisj : ∀ y1 ∈ S, ∀ y2 ∈ S, y1 ≠ y2 →
      Disjoint ((L3Set S y1).image (fun x => (x, y1))) ((L3Set S y2).image (fun x => (x, y2))) := by
    intro y1 _ y2 _ hne; rw [disjoint_left]; intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨_, _, h1⟩; rcases mem_image.mp hp2 with ⟨_, _, h2⟩
    exact hne ((Prod.mk.inj (h1.trans h2.symm)).2)
  have hpairs_card : pairs.card = sumN S (fun y => (L3Set S y).card) := by
    dsimp only [pairs]; rw [card_biUnion_sumN hdisj]
    exact sumN_congr (fun y _ => card_image_of_injOn (fun x1 _ x2 _ h => (Prod.mk.inj h).1))
  rw [← hpairs_card]; symm
  refine card_bij (fun p _ => ({p.1, p.2, 2 * p.2 - p.1} : Finset ℤ)) ?_ ?_ ?_
  · intro p hp
    rcases mem_biUnion.mp hp with ⟨y, hyS, hp_im⟩
    rcases mem_image.mp hp_im with ⟨x, hxL, rfl⟩
    simp only [L3Set, mem_filter] at hxL
    have hlt : x < y := hxL.1.2
    let d : ℕ := (y - x).toNat
    have hd_pos : 0 < d := by dsimp only [d]; omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ⟨x, d, hd_pos, ?_⟩⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> [exact hxL.1.1; exact hyS; exact hxL.2]
    · rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
    · have h1 : x + (d : ℤ) = y := by dsimp only [d]; omega
      have h2 : x + 2 * (d : ℤ) = 2 * y - x := by dsimp only [d]; omega
      rw [h1, h2]
  · intro p1 hp1 p2 hp2 heq
    rcases mem_biUnion.mp hp1 with ⟨y1, _, hp1_im⟩; rcases mem_image.mp hp1_im with ⟨x1, hx1L, rfl⟩
    rcases mem_biUnion.mp hp2 with ⟨y2, _, hp2_im⟩; rcases mem_image.mp hp2_im with ⟨x2, hx2L, rfl⟩
    simp only [L3Set, mem_filter] at hx1L hx2L
    have hlt1 : x1 < y1 := hx1L.1.2; have hlt2 : x2 < y2 := hx2L.1.2
    dsimp only at heq
    have hx1_in : x1 ∈ ({x2, y2, 2 * y2 - x2} : Finset ℤ) := heq ▸ (by simp)
    have hx2_in : x2 ∈ ({x1, y1, 2 * y1 - x1} : Finset ℤ) := heq.symm ▸ (by simp)
    have hz1_in : 2 * y1 - x1 ∈ ({x2, y2, 2 * y2 - x2} : Finset ℤ) := heq ▸ (by simp)
    have hz2_in : 2 * y2 - x2 ∈ ({x1, y1, 2 * y1 - x1} : Finset ℤ) := heq.symm ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hx1_in hx2_in hz1_in hz2_in
    exact Prod.ext (by omega) (by omega)
  · intro T hT
    rcases mem_filter.mp hT with ⟨hpow, ⟨a, d, hd, hTeq⟩⟩
    have hsub := (mem_powersetCard.mp hpow).1
    have haS : a ∈ S := hsub (by rw [hTeq]; simp)
    have hyS : a + (d : ℤ) ∈ S := hsub (by rw [hTeq]; simp)
    have hzS : a + 2 * (d : ℤ) ∈ S := hsub (by rw [hTeq]; simp)
    refine ⟨(a, a + (d : ℤ)), ?_, ?_⟩
    · refine mem_biUnion.mpr ⟨a + (d : ℤ), hyS, mem_image.mpr ⟨a, ?_, rfl⟩⟩
      simp only [L3Set, mem_filter]
      refine ⟨⟨haS, by omega⟩, ?_⟩
      have heq2 : 2 * (a + (d : ℤ)) - a = a + 2 * (d : ℤ) := by omega
      rw [heq2]; exact hzS
    · dsimp only
      have heq2 : 2 * (a + (d : ℤ)) - a = a + 2 * (d : ℤ) := by omega
      rw [heq2, hTeq]

lemma ap4SubsetsZ_card_eq_sum_L4 (S : Finset ℤ) :
    (ap4SubsetsZ S).card = sumN S (fun y => (L4Set S y).card) := by
  let pairs := S.biUnion (fun y => (L4Set S y).image (fun x => (x, y)))
  have hdisj : ∀ y1 ∈ S, ∀ y2 ∈ S, y1 ≠ y2 →
      Disjoint ((L4Set S y1).image (fun x => (x, y1))) ((L4Set S y2).image (fun x => (x, y2))) := by
    intro y1 _ y2 _ hne; rw [disjoint_left]; intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨_, _, h1⟩; rcases mem_image.mp hp2 with ⟨_, _, h2⟩
    exact hne ((Prod.mk.inj (h1.trans h2.symm)).2)
  have hpairs_card : pairs.card = sumN S (fun y => (L4Set S y).card) := by
    dsimp only [pairs]; rw [card_biUnion_sumN hdisj]
    exact sumN_congr (fun y _ => card_image_of_injOn (fun x1 _ x2 _ h => (Prod.mk.inj h).1))
  rw [← hpairs_card]; symm
  refine card_bij (fun p _ => ({p.1, p.2, 2 * p.2 - p.1, 3 * p.2 - 2 * p.1} : Finset ℤ)) ?_ ?_ ?_
  · intro p hp
    rcases mem_biUnion.mp hp with ⟨y, hyS, hp_im⟩
    rcases mem_image.mp hp_im with ⟨x, hxL, rfl⟩
    simp only [L4Set, mem_filter] at hxL
    have hlt : x < y := hxL.1.2
    let d : ℕ := (y - x).toNat
    have hd_pos : 0 < d := by dsimp only [d]; omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ⟨x, d, hd_pos, ?_⟩⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> [exact hxL.1.1; exact hyS; exact hxL.2.1; exact hxL.2.2]
    · rw [card_insert_of_notMem (by simp; omega),
          card_insert_of_notMem (by simp; omega),
          card_pair (by omega)]
    · have h1 : x + (d : ℤ) = y := by dsimp only [d]; omega
      have h2 : x + 2 * (d : ℤ) = 2 * y - x := by dsimp only [d]; omega
      have h3 : x + 3 * (d : ℤ) = 3 * y - 2 * x := by dsimp only [d]; omega
      rw [h1, h2, h3]
  · intro p1 hp1 p2 hp2 heq
    rcases mem_biUnion.mp hp1 with ⟨y1, _, hp1_im⟩; rcases mem_image.mp hp1_im with ⟨x1, hx1L, rfl⟩
    rcases mem_biUnion.mp hp2 with ⟨y2, _, hp2_im⟩; rcases mem_image.mp hp2_im with ⟨x2, hx2L, rfl⟩
    simp only [L4Set, mem_filter] at hx1L hx2L
    have hlt1 : x1 < y1 := hx1L.1.2; have hlt2 : x2 < y2 := hx2L.1.2
    dsimp only at heq
    have hx1_in : x1 ∈ ({x2, y2, 2 * y2 - x2, 3 * y2 - 2 * x2} : Finset ℤ) := heq ▸ (by simp)
    have hx2_in : x2 ∈ ({x1, y1, 2 * y1 - x1, 3 * y1 - 2 * x1} : Finset ℤ) := heq.symm ▸ (by simp)
    have hw1_in : 3 * y1 - 2 * x1 ∈ ({x2, y2, 2 * y2 - x2, 3 * y2 - 2 * x2} : Finset ℤ) := heq ▸ (by simp)
    have hw2_in : 3 * y2 - 2 * x2 ∈ ({x1, y1, 2 * y1 - x1, 3 * y1 - 2 * x1} : Finset ℤ) := heq.symm ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hx1_in hx2_in hw1_in hw2_in
    have hx_eq : x1 = x2 := by omega
    have hw_eq : 3 * y1 - 2 * x1 = 3 * y2 - 2 * x2 := by omega
    exact Prod.ext hx_eq (by omega)
  · intro Q hQ
    rcases mem_filter.mp hQ with ⟨hpow, ⟨a, d, hd, hQeq⟩⟩
    have hsub := (mem_powersetCard.mp hpow).1
    have haS : a ∈ S := hsub (by rw [hQeq]; simp)
    have hyS : a + (d : ℤ) ∈ S := hsub (by rw [hQeq]; simp)
    have hzS : a + 2 * (d : ℤ) ∈ S := hsub (by rw [hQeq]; simp)
    have hwS : a + 3 * (d : ℤ) ∈ S := hsub (by rw [hQeq]; simp)
    refine ⟨(a, a + (d : ℤ)), ?_, ?_⟩
    · refine mem_biUnion.mpr ⟨a + (d : ℤ), hyS, mem_image.mpr ⟨a, ?_, rfl⟩⟩
      simp only [L4Set, mem_filter]
      refine ⟨⟨haS, by omega⟩, ?_, ?_⟩
      · have heq2 : 2 * (a + (d : ℤ)) - a = a + 2 * (d : ℤ) := by omega
        rw [heq2]; exact hzS
      · have heq3 : 3 * (a + (d : ℤ)) - 2 * a = a + 3 * (d : ℤ) := by omega
        rw [heq3]; exact hwS
    · dsimp only
      have heq2 : 2 * (a + (d : ℤ)) - a = a + 2 * (d : ℤ) := by omega
      have heq3 : 3 * (a + (d : ℤ)) - 2 * a = a + 3 * (d : ℤ) := by omega
      rw [heq2, heq3, hQeq]

lemma L3Set_card_le {S : Finset ℤ} {y : ℤ} (hy : y ∈ S) :
    (L3Set S y).card ≤ min (ltCount S y) (S.card - 1 - ltCount S y) := by
  refine le_min (card_le_card (filter_subset _ _)) ?_
  rw [← gtCount_eq S hy]
  refine card_le_card_of_injOn (fun x => 2 * y - x) ?_ ?_
  · intro x hx; rw [mem_coe] at hx ⊢; simp only [L3Set, mem_filter] at hx; dsimp only
    have hlt : x < y := hx.1.2
    exact mem_filter.mpr ⟨hx.2, by omega⟩
  · intro x1 _ x2 _ heq; dsimp only at heq; omega

lemma L4Set_card_le {S : Finset ℤ} (hne : S.Nonempty) {y : ℤ} (hy : y ∈ S) :
    (L4Set S y).card ≤
      if ltCount S y < S.card - 1 then min (ltCount S y) (S.card - 2 - ltCount S y) else 0 := by
  let M := S.max' hne
  have hMS : M ∈ S := S.max'_mem hne
  split_ifs with hlt_top
  · refine le_min (card_le_card (filter_subset _ _)) ?_
    have hgt_M : y < M := by
      by_contra hge
      have hyM : y = M := le_antisymm (S.le_max' y hy) (le_of_not_gt hge)
      have hgt0 : (S.filter (fun z => y < z)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro z hz; rw [mem_filter] at hz; have := S.le_max' z hz.1; omega
      have hgeq := gtCount_eq S hy; omega
    have hM_in_gt : M ∈ S.filter (fun z => y < z) := mem_filter.mpr ⟨hMS, hgt_M⟩
    have herase_card : ((S.filter (fun z => y < z)).erase M).card = S.card - 2 - ltCount S y := by
      rw [card_erase_of_mem hM_in_gt, gtCount_eq S hy]; omega
    rw [← herase_card]
    refine card_le_card_of_injOn (fun x => 2 * y - x) ?_ ?_
    · intro x hx; rw [mem_coe] at hx ⊢; simp only [L4Set, mem_filter] at hx; dsimp only
      have hxy : x < y := hx.1.2
      have hw_le_M : 3 * y - 2 * x ≤ M := S.le_max' _ hx.2.2
      exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨hx.2.1, by omega⟩⟩
    · intro x1 _ x2 _ heq; dsimp only at heq; omega
  · have hemp : L4Set S y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx; simp only [L4Set, mem_filter] at hx
      have hxy : x < y := hx.1.2
      have h1 : 2 * y - x ∈ S.filter (fun z => y < z) := mem_filter.mpr ⟨hx.2.1, by omega⟩
      have h2 : 3 * y - 2 * x ∈ S.filter (fun z => y < z) := mem_filter.mpr ⟨hx.2.2, by omega⟩
      have hne12 : 2 * y - x ≠ 3 * y - 2 * x := by omega
      have hge2 : 2 ≤ (S.filter (fun z => y < z)).card := by
        rw [← card_pair hne12]
        refine card_le_card (fun z hz => ?_)
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hgeq := gtCount_eq S hy
      have hlt_c := ltCount_lt_card hy; omega
    rw [hemp, card_empty]

lemma sum_L3_bound_eq_gBound (S : Finset ℤ) :
    sumN S (fun y => min (ltCount S y) (S.card - 1 - ltCount S y)) = gBound S.card := by
  unfold gBound
  rw [← ltCount_image_eq_range S, sumN_image (ltCount_injOn S)]

lemma sum_L4_bound_eq_gBound_pred (S : Finset ℤ) (hne : S.Nonempty) :
    sumN S (fun y => if ltCount S y < S.card - 1 then min (ltCount S y) (S.card - 2 - ltCount S y) else 0) =
      gBound (S.card - 1) := by
  have hbij : sumN S (fun y => if ltCount S y < S.card - 1 then min (ltCount S y) (S.card - 2 - ltCount S y) else 0) =
      sumN (Finset.range S.card) (fun i => if i < S.card - 1 then min i (S.card - 2 - i) else 0) := by
    rw [← ltCount_image_eq_range S, sumN_image (ltCount_injOn S)]
  rw [hbij]
  have hc_pos : 1 ≤ S.card := card_pos.mpr hne
  rcases (⟨S.card - 1, by omega⟩ : ∃ m, S.card = m + 1) with ⟨m, hm⟩
  rw [hm]
  simp only [Nat.add_sub_cancel]
  rw [sumN_range_succ]
  simp only [lt_irrefl, ↓reduceIte, Nat.add_zero]
  unfold gBound
  refine sumN_congr (fun i hi => ?_)
  rw [mem_range] at hi
  have hsub : m + 1 - 2 - i = m - 1 - i := by omega
  rw [hsub]; simp [hi]

lemma two_mul_choose_two (n : ℕ) : 2 * (Nat.choose n 2) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ t =>
      have hch : Nat.choose (t + 1 + 1) 2 = Nat.choose (t + 1) 2 + (t + 1) := by
        simp [Nat.choose_succ_succ]; omega
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hmul : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by
        have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * (t + 1) + 1 * (t + 1) := Nat.add_mul (t + 1) 1 (t + 1)
        have h2 : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) * 1 := Nat.mul_add (t + 1) t 1
        omega
      omega

lemma choose_two_eq_gBound_pair (m : ℕ) :
    Nat.choose (m + 2) 2 = gBound (m + 2) + gBound (m + 1) + m + 1 := by
  have hg := two_mul_gBound_pair (m + 2) (by omega)
  have hc := two_mul_choose_two (m + 2)
  have hs1 : m + 2 - 1 = m + 1 := by omega
  have hs2 : m + 2 - 2 = m := by omega
  rw [hs1, hs2] at hg; rw [hs1] at hc
  have hdiff : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
    rw [Nat.add_mul m 2 (m + 1), Nat.mul_comm m (m + 1)]
  omega

/-- **Theorem 4 (Unconditional `Lemma B` over `ℤ`):** `0 ≤ f4Z S` for every `S : Finset ℤ`. -/
theorem f4Z_nonneg (S : Finset ℤ) : 0 ≤ f4Z S := by
  by_cases hne : S.Nonempty
  · have hc_pos : 1 ≤ S.card := card_pos.mpr hne
    have h3 : (ap3SubsetsZ S).card ≤ gBound S.card := by
      rw [ap3SubsetsZ_card_eq_sum_L3, ← sum_L3_bound_eq_gBound S]
      exact sumN_le_sumN S (fun y hy => L3Set_card_le hy)
    have h4 : (ap4SubsetsZ S).card ≤ gBound (S.card - 1) := by
      rw [ap4SubsetsZ_card_eq_sum_L4, ← sum_L4_bound_eq_gBound_pred S hne]
      exact sumN_le_sumN S (fun y hy => L4Set_card_le hne hy)
    have hpow2 : (S.powersetCard 2).card = Nat.choose S.card 2 := card_powersetCard 2 S
    unfold f4Z; rw [hpow2]
    by_cases hge2 : 2 ≤ S.card
    · rcases (⟨S.card - 2, by omega⟩ : ∃ m : ℕ, S.card = m + 2) with ⟨m, hm⟩
      rw [hm] at h3 h4 ⊢
      have hs1 : m + 2 - 1 = m + 1 := by omega
      rw [hs1] at h4
      have hrel := choose_two_eq_gBound_pair m
      omega
    · have hc1 : S.card = 1 := by omega
      rw [hc1] at h3 h4 ⊢
      simp only [Nat.sub_self] at h4
      rw [gBound_one] at h3; rw [gBound_zero] at h4
      have h30 : (ap3SubsetsZ S).card = 0 := by omega
      have h40 : (ap4SubsetsZ S).card = 0 := by omega
      have hc12 : Nat.choose 1 2 = 0 := rfl
      rw [h30, h40, hc12]; omega
  · rw [not_nonempty_iff_eq_empty] at hne; subst hne
    have h3 : ap3SubsetsZ ∅ = ∅ := by simp [ap3SubsetsZ]
    have h4 : ap4SubsetsZ ∅ = ∅ := by simp [ap4SubsetsZ]
    unfold f4Z; rw [h3, h4]; simp

/-- **Theorem 5 (Strict Positivity for `6 ≤ S.card`):** Every finite `S ⊆ ℤ` with `6 ≤ S.card` has `1 ≤ f4Z S`. -/
theorem f4Z_pos_of_six_le_card {S : Finset ℤ} (h6 : 6 ≤ S.card) : 1 ≤ f4Z S := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  have h4_lt : (ap4SubsetsZ S).card < gBound (S.card - 1) := by
    by_contra hnot_lt
    have h4_le : (ap4SubsetsZ S).card ≤ gBound (S.card - 1) := by
      rw [ap4SubsetsZ_card_eq_sum_L4, ← sum_L4_bound_eq_gBound_pred S hne]
      exact sumN_le_sumN S (fun y hy => L4Set_card_le hne hy)
    have h4_eq : sumN S (fun y => (L4Set S y).card) =
        sumN S (fun y => if ltCount S y < S.card - 1 then min (ltCount S y) (S.card - 2 - ltCount S y) else 0) := by
      rw [← ap4SubsetsZ_card_eq_sum_L4, sum_L4_bound_eq_gBound_pred S hne]; omega
    have hpt := sumN_eq_iff S (fun y hy => L4Set_card_le hne hy) h4_eq
    have hex_idx : ∀ k < S.card, ∃ y ∈ S, ltCount S y = k := by
      intro k hk
      have hk_in : k ∈ S.image (ltCount S) := by rw [ltCount_image_eq_range S]; exact mem_range.mpr hk
      exact mem_image.mp hk_in
    rcases hex_idx (S.card - 4) (by omega) with ⟨a, haS, ha_k⟩
    rcases hex_idx (S.card - 3) (by omega) with ⟨b, hbS, hb_k⟩
    rcases hex_idx (S.card - 2) (by omega) with ⟨c, hcS, hc_k⟩
    rcases hex_idx (S.card - 1) (by omega) with ⟨d, hdS, hd_k⟩
    have hlt_of_idx : ∀ u ∈ S, ∀ v ∈ S, ltCount S u < ltCount S v → u < v := by
      intro u _ v _ hlt_uv
      by_contra hge
      have hsub : S.filter (fun z => z < v) ⊆ S.filter (fun z => z < u) :=
        fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_lt_of_le (mem_filter.mp hz).2 (le_of_not_gt hge)⟩
      have hle_c := card_le_card hsub; dsimp only [ltCount] at hlt_uv; omega
    have hab : a < b := hlt_of_idx a haS b hbS (by omega)
    have hbc : b < c := hlt_of_idx b hbS c hcS (by omega)
    have hcd : c < d := hlt_of_idx c hcS d hdS (by omega)
    have htop : ∀ z ∈ S, a < z → z = b ∨ z = c ∨ z = d := by
      intro z hz haz
      have hkz := ltCount_lt_card hz
      have hgt_a : ltCount S a < ltCount S z := by
        by_contra hle
        have hza : z ≤ a := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt
          · exact le_of_eq (ltCount_injOn S hz haS heq)
          · exact le_of_lt (hlt_of_idx z hz a haS hlt)
        omega
      have hcases : ltCount S z = S.card - 3 ∨ ltCount S z = S.card - 2 ∨ ltCount S z = S.card - 1 := by omega
      rcases hcases with h1 | h2 | h3
      · exact Or.inl (ltCount_injOn S hz hbS (h1.trans hb_k.symm))
      · exact Or.inr (Or.inl (ltCount_injOn S hz hcS (h2.trans hc_k.symm)))
      · exact Or.inr (Or.inr (ltCount_injOn S hz hdS (h3.trans hd_k.symm)))
    have hb_card : (L4Set S b).card = 1 := by
      have h := hpt b hbS; rw [hb_k] at h
      have hcond : S.card - 3 < S.card - 1 := by omega
      simp only [hcond, ↓reduceIte] at h; omega
    rcases card_pos.mp (by omega : 0 < (L4Set S b).card) with ⟨xb, hxb⟩
    simp only [L4Set, mem_filter] at hxb
    have hxb_lt : xb < b := hxb.1.2
    have h2b := htop (2 * b - xb) hxb.2.1 (by omega)
    have h3b := htop (3 * b - 2 * xb) hxb.2.2 (by omega)
    have h_bcd : d - c = c - b := by
      rcases h2b with h2 | h2 | h2 <;> rcases h3b with h3 | h3 | h3 <;> omega
    have ha_card : (L4Set S a).card = 2 := by
      have h := hpt a haS; rw [ha_k] at h
      have hcond : S.card - 4 < S.card - 1 := by omega
      simp only [hcond, ↓reduceIte] at h; omega
    rcases one_lt_card.mp (by omega : 1 < (L4Set S a).card) with ⟨x1, hx1, x2, hx2, hne12⟩
    simp only [L4Set, mem_filter] at hx1 hx2
    have ha_step : ∀ x : ℤ, x ∈ L4Set S a → 2 * a - x = b := by
      intro x hx; simp only [L4Set, mem_filter] at hx
      have hx_lt : x < a := hx.1.2
      have h2 := htop (2 * a - x) hx.2.1 (by omega)
      have h3 := htop (3 * a - 2 * x) hx.2.2 (by omega)
      rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> omega
    have hb1 : 2 * a - x1 = b := ha_step x1 (by simp only [L4Set, mem_filter]; exact hx1)
    have hb2 : 2 * a - x2 = b := ha_step x2 (by simp only [L4Set, mem_filter]; exact hx2)
    omega
  have h3 : (ap3SubsetsZ S).card ≤ gBound S.card := by
    rw [ap3SubsetsZ_card_eq_sum_L3, ← sum_L3_bound_eq_gBound S]
    exact sumN_le_sumN S (fun y hy => L3Set_card_le hy)
  have hpow2 : (S.powersetCard 2).card = Nat.choose S.card 2 := card_powersetCard 2 S
  unfold f4Z; rw [hpow2]
  rcases (⟨S.card - 2, by omega⟩ : ∃ m : ℕ, S.card = m + 2) with ⟨m, hm⟩
  rw [hm] at h3 h4_lt ⊢
  have hs1 : m + 2 - 1 = m + 1 := by omega
  rw [hs1] at h4_lt
  have hrel := choose_two_eq_gBound_pair m
  omega

def apRangeZ (a : ℤ) (d : ℕ) (r : ℕ) : Finset ℤ :=
  (Finset.range r).image (fun k : ℕ => a + (k : ℤ) * (d : ℤ))

lemma mem_apRangeZ_idx (a : ℤ) (d r i : ℕ) (hi : i < r) :
    a + (i : ℤ) * (d : ℤ) ∈ apRangeZ a d r :=
  mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩

lemma mk_mem_ap3SubsetsZ {S : Finset ℤ} {b : ℤ} {step : ℕ} (hstep : 0 < step)
    (h0 : b ∈ S) (h1 : b + (step : ℤ) ∈ S) (h2 : b + 2 * (step : ℤ) ∈ S) :
    ({b, b + (step : ℤ), b + 2 * (step : ℤ)} : Finset ℤ) ∈ ap3SubsetsZ S := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ⟨b, step, hstep, rfl⟩⟩
  · intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]

lemma mk_mem_ap4SubsetsZ {S : Finset ℤ} {b : ℤ} {step : ℕ} (hstep : 0 < step)
    (h0 : b ∈ S) (h1 : b + (step : ℤ) ∈ S) (h2 : b + 2 * (step : ℤ) ∈ S) (h3 : b + 3 * (step : ℤ) ∈ S) :
    ({b, b + (step : ℤ), b + 2 * (step : ℤ), b + 3 * (step : ℤ)} : Finset ℤ) ∈ ap4SubsetsZ S := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ⟨b, step, hstep, rfl⟩⟩
  · intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega),
        card_pair (by omega)]

lemma isAP_of_isAP3Z {T : Finset ℤ} (h : IsAP3Z T) : IsAP T := by
  rcases h with ⟨a, d, hd, rfl⟩
  have hc : ({a, a + (d : ℤ), a + 2 * (d : ℤ)} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  refine ⟨⟨a, by simp⟩, a, d, hd, ?_⟩
  rw [hc]; ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; omega

lemma isAP_of_isAP4Z {Q : Finset ℤ} (h : IsAP4Z Q) : IsAP Q := by
  rcases h with ⟨a, d, hd, rfl⟩
  have hc : ({a, a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ)} : Finset ℤ).card = 4 := by
    rw [card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega),
        card_pair (by omega)]
  refine ⟨⟨a, by simp⟩, a, d, hd, ?_⟩
  rw [hc]; ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega

/-- Fast ordered-triple classification in a 4-AP. -/
lemma ordered_triple_in_ap4Z {a : ℤ} {d : ℕ} (hd : 0 < d) {x y z : ℤ}
    (hxy : x < y) (hyz : y < z)
    (hx : x = a ∨ x = a + (d : ℤ) ∨ x = a + 2 * (d : ℤ) ∨ x = a + 3 * (d : ℤ))
    (hy : y = a ∨ y = a + (d : ℤ) ∨ y = a + 2 * (d : ℤ) ∨ y = a + 3 * (d : ℤ))
    (hz : z = a ∨ z = a + (d : ℤ) ∨ z = a + 2 * (d : ℤ) ∨ z = a + 3 * (d : ℤ)) :
    (x = a ∧ y = a + (d : ℤ) ∧ z = a + 2 * (d : ℤ)) ∨
    (x = a + (d : ℤ) ∧ y = a + 2 * (d : ℤ) ∧ z = a + 3 * (d : ℤ)) ∨
    (x = a ∧ y = a + (d : ℤ) ∧ z = a + 3 * (d : ℤ)) ∨
    (x = a ∧ y = a + 2 * (d : ℤ) ∧ z = a + 3 * (d : ℤ)) := by
  have hz_le : z ≤ a + 3 * (d : ℤ) := by rcases hz with h | h | h | h <;> omega
  have hy_bounds : a < y ∧ y ≤ a + 2 * (d : ℤ) := by
    have hx_ge : a ≤ x := by rcases hx with h | h | h | h <;> omega
    rcases hy with h | h | h | h <;> omega
  rcases hx with rfl | rfl | hx2 | hx3
  · rcases hy with hy0 | rfl | rfl | hy3
    · omega
    · rcases hz with hz0 | hz1 | rfl | rfl <;> omega
    · rcases hz with hz0 | hz1 | hz2 | rfl <;> omega
    · omega
  · rcases hy with hy0 | hy1 | rfl | hy3
    · omega
    · omega
    · rcases hz with hz0 | hz1 | hz2 | rfl <;> omega
    · omega
  · omega
  · omega

/-- **Theorem 6 (Exact Zero-Locus Classification of `f4Z` over `ℤ`):**
For every nonempty `S : Finset ℤ`, `f4Z S = 0 ↔ IsAP S ∧ S.card ≤ 5`. -/
theorem f4Z_eq_zero_iff_isAP_and_card_le_five {S : Finset ℤ} (hne : S.Nonempty) :
    f4Z S = 0 ↔ IsAP S ∧ S.card ≤ 5 := by
  constructor
  · intro hf0
    have hle5 : S.card ≤ 5 := by
      by_contra hgt
      have hpos := f4Z_pos_of_six_le_card (by omega : 6 ≤ S.card); omega
    refine ⟨?_, hle5⟩
    have hc_pos : 1 ≤ S.card := card_pos.mpr hne
    have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    rcases hcases with hc1 | hc2 | hc3 | hc4 | hc5
    · rcases card_eq_one.mp hc1 with ⟨a, rfl⟩
      exact ⟨⟨a, by simp⟩, a, 1, by omega, by simp⟩
    · rcases card_eq_two.mp hc2 with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · let d : ℕ := (y - x).toNat
        refine ⟨⟨x, by simp⟩, x, d, by dsimp only [d]; omega, ?_⟩
        rw [card_pair hxy]; ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, by omega⟩
          · refine ⟨1, by omega, ?_⟩; dsimp only [d]; simp; omega
        · rintro ⟨k, hk, rfl⟩
          have hk2 : k = 0 ∨ k = 1 := by omega
          rcases hk2 with rfl | rfl
          · left; omega
          · right; dsimp only [d]; simp; omega
      · let d : ℕ := (x - y).toNat
        refine ⟨⟨x, by simp⟩, y, d, by dsimp only [d]; omega, ?_⟩
        rw [card_pair hxy]; ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · refine ⟨1, by omega, ?_⟩; dsimp only [d]; simp; omega
          · exact ⟨0, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          have hk2 : k = 0 ∨ k = 1 := by omega
          rcases hk2 with rfl | rfl
          · right; simp
          · left; dsimp only [d]; simp; omega
    · have hpow2 : (S.powersetCard 2).card = 3 := by rw [card_powersetCard, hc3]; rfl
      have h4_0 : (ap4SubsetsZ S).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro Q hQ
        have hsub := (mem_powersetCard.mp (mem_filter.mp hQ).1).1
        have hcQ := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
        have := card_le_card hsub; omega
      unfold f4Z at hf0; rw [hc3, hpow2, h4_0] at hf0
      rcases card_pos.mp (by omega : 0 < (ap3SubsetsZ S).card) with ⟨T, hT⟩
      rcases mem_filter.mp hT with ⟨hTpow, hTap3⟩
      rcases mem_powersetCard.mp hTpow with ⟨hTS, hTc3⟩
      exact (eq_of_subset_of_card_le hTS (by omega)) ▸ isAP_of_isAP3Z hTap3
    · have hpow2 : (S.powersetCard 2).card = 6 := by rw [card_powersetCard, hc4]; rfl
      have hg2 : gBound 2 = 0 := by have h := gBound_step_two 0; rw [gBound_zero] at h; exact h
      have hg4 : gBound 4 = 2 := by have h := gBound_step_two 2; rw [hg2] at h; exact h
      have h3_le : (ap3SubsetsZ S).card ≤ 2 := by
        have h := ap3SubsetsZ_card_eq_sum_L3 S ▸
          (sum_L3_bound_eq_gBound S ▸ sumN_le_sumN S (fun y hy => L3Set_card_le hy))
        rw [hc4, hg4] at h; exact h
      unfold f4Z at hf0; rw [hc4, hpow2] at hf0
      rcases card_pos.mp (by omega : 0 < (ap4SubsetsZ S).card) with ⟨Q, hQ⟩
      rcases mem_filter.mp hQ with ⟨hQpow, hQap4⟩
      rcases mem_powersetCard.mp hQpow with ⟨hQS, hQc4⟩
      exact (eq_of_subset_of_card_le hQS (by omega)) ▸ isAP_of_isAP4Z hQap4
    · have hpow2 : (S.powersetCard 2).card = 10 := by rw [card_powersetCard, hc5]; rfl
      have hg3 : gBound 3 = 1 := by have h := gBound_step_two 1; rw [gBound_one] at h; exact h
      have hg5 : gBound 5 = 4 := by have h := gBound_step_two 3; rw [hg3] at h; exact h
      have h3_le : (ap3SubsetsZ S).card ≤ 4 := by
        have h := ap3SubsetsZ_card_eq_sum_L3 S ▸
          (sum_L3_bound_eq_gBound S ▸ sumN_le_sumN S (fun y hy => L3Set_card_le hy))
        rw [hc5, hg5] at h; exact h
      unfold f4Z at hf0; rw [hc5, hpow2] at hf0
      rcases one_lt_card.mp (by omega : 1 < (ap4SubsetsZ S).card) with ⟨Q1, hQ1, Q2, hQ2, hQne⟩
      rcases mem_filter.mp hQ1 with ⟨hQ1pow, ⟨a1, d1, hd1, hQ1eq⟩⟩
      rcases mem_filter.mp hQ2 with ⟨hQ2pow, ⟨a2, d2, hd2, hQ2eq⟩⟩
      rcases mem_powersetCard.mp hQ1pow with ⟨hQ1S, hQ1c⟩
      rcases mem_powersetCard.mp hQ2pow with ⟨hQ2S, hQ2c⟩
      have hunion_le : (Q1 ∪ Q2).card ≤ 5 := hc5 ▸ card_le_card (union_subset hQ1S hQ2S)
      have hinter_ge3 : 3 ≤ (Q1 ∩ Q2).card := by
        have hci := card_union_add_card_inter Q1 Q2; omega
      have h4_in_Q1 : a1 ∈ Q1 ∧ a1 + (d1 : ℤ) ∈ Q1 ∧ a1 + 2 * (d1 : ℤ) ∈ Q1 ∧ a1 + 3 * (d1 : ℤ) ∈ Q1 := by
        rw [hQ1eq]; simp
      have h_at_most_one_miss : ¬ (∃ x ∈ Q1, ∃ y ∈ Q1, x ≠ y ∧ x ∉ Q2 ∧ y ∉ Q2) := by
        rintro ⟨x, hx1, y, hy1, hxy, hx2, hy2⟩
        have hsdiff_ge2 : 2 ≤ (Q1 \ Q2).card := by
          rw [← card_pair hxy]
          refine card_le_card (fun z hz => ?_)
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact mem_sdiff.mpr ⟨by assumption, by assumption⟩
        have hsplit := card_sdiff_add_card_inter Q1 Q2; omega
      have h3_cases :
          (a1 ∈ Q2 ∧ a1 + (d1 : ℤ) ∈ Q2 ∧ a1 + 2 * (d1 : ℤ) ∈ Q2) ∨
          (a1 + (d1 : ℤ) ∈ Q2 ∧ a1 + 2 * (d1 : ℤ) ∈ Q2 ∧ a1 + 3 * (d1 : ℤ) ∈ Q2) ∨
          (a1 ∈ Q2 ∧ a1 + (d1 : ℤ) ∈ Q2 ∧ a1 + 3 * (d1 : ℤ) ∈ Q2) ∨
          (a1 ∈ Q2 ∧ a1 + 2 * (d1 : ℤ) ∈ Q2 ∧ a1 + 3 * (d1 : ℤ) ∈ Q2) := by
        by_cases hm0 : a1 ∈ Q2
        · by_cases hm1 : a1 + (d1 : ℤ) ∈ Q2
          · by_cases hm2 : a1 + 2 * (d1 : ℤ) ∈ Q2
            · exact Or.inl ⟨hm0, hm1, hm2⟩
            · have hm3 : a1 + 3 * (d1 : ℤ) ∈ Q2 := by
                by_contra h; exact h_at_most_one_miss ⟨_, h4_in_Q1.2.2.1, _, h4_in_Q1.2.2.2, by omega, hm2, h⟩
              exact Or.inr (Or.inr (Or.inl ⟨hm0, hm1, hm3⟩))
          · have hm2 : a1 + 2 * (d1 : ℤ) ∈ Q2 := by
              by_contra h; exact h_at_most_one_miss ⟨_, h4_in_Q1.2.1, _, h4_in_Q1.2.2.1, by omega, hm1, h⟩
            have hm3 : a1 + 3 * (d1 : ℤ) ∈ Q2 := by
              by_contra h; exact h_at_most_one_miss ⟨_, h4_in_Q1.2.1, _, h4_in_Q1.2.2.2, by omega, hm1, h⟩
            exact Or.inr (Or.inr (Or.inr ⟨hm0, hm2, hm3⟩))
        · have hm1 : a1 + (d1 : ℤ) ∈ Q2 := by
            by_contra h; exact h_at_most_one_miss ⟨_, h4_in_Q1.1, _, h4_in_Q1.2.1, by omega, hm0, h⟩
          have hm2 : a1 + 2 * (d1 : ℤ) ∈ Q2 := by
            by_contra h; exact h_at_most_one_miss ⟨_, h4_in_Q1.1, _, h4_in_Q1.2.2.1, by omega, hm0, h⟩
          have hm3 : a1 + 3 * (d1 : ℤ) ∈ Q2 := by
            by_contra h; exact h_at_most_one_miss ⟨_, h4_in_Q1.1, _, h4_in_Q1.2.2.2, by omega, hm0, h⟩
          exact Or.inr (Or.inl ⟨hm1, hm2, hm3⟩)
      have h_five_ap : ∃ (b : ℤ) (d : ℕ), 0 < d ∧
          ({b, b + (d : ℤ), b + 2 * (d : ℤ), b + 3 * (d : ℤ), b + 4 * (d : ℤ)} : Finset ℤ) ⊆ S := by
        rcases h3_cases with ⟨u0, u1, u2⟩ | ⟨u1, u2, u3⟩ | ⟨u0, u1, u3⟩ | ⟨u0, u2, u3⟩
        · rw [hQ2eq] at u0 u1 u2; simp only [mem_insert, mem_singleton] at u0 u1 u2
          have htr := ordered_triple_in_ap4Z hd2 (by omega) (by omega) u0 u1 u2
          have hrel : d1 = d2 ∧ a2 = a1 - (d1 : ℤ) := by
            rcases htr with h | h | h | h
            · exfalso; apply hQne; rw [hQ1eq, hQ2eq]
              have hd_eq : (d1 : ℤ) = (d2 : ℤ) := by omega
              have ha_eq : a1 = a2 := by omega
              rw [ha_eq, hd_eq]
            · omega
            · omega
            · omega
          refine ⟨a2, d1, hd1, ?_⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          have ha2_in : a2 ∈ S := hQ2S (by rw [hQ2eq]; simp)
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact ha2_in
          · have : a2 + (d1 : ℤ) = a1 := by omega
            rw [this]; exact hQ1S h4_in_Q1.1
          · have : a2 + 2 * (d1 : ℤ) = a1 + (d1 : ℤ) := by omega
            rw [this]; exact hQ1S h4_in_Q1.2.1
          · have : a2 + 3 * (d1 : ℤ) = a1 + 2 * (d1 : ℤ) := by omega
            rw [this]; exact hQ1S h4_in_Q1.2.2.1
          · have : a2 + 4 * (d1 : ℤ) = a1 + 3 * (d1 : ℤ) := by omega
            rw [this]; exact hQ1S h4_in_Q1.2.2.2
        · rw [hQ2eq] at u1 u2 u3; simp only [mem_insert, mem_singleton] at u1 u2 u3
          have htr := ordered_triple_in_ap4Z hd2 (by omega) (by omega) u1 u2 u3
          have hrel : d1 = d2 ∧ a2 = a1 + (d1 : ℤ) := by
            rcases htr with h | h | h | h
            · omega
            · exfalso; apply hQne; rw [hQ1eq, hQ2eq]
              have hd_eq : (d1 : ℤ) = (d2 : ℤ) := by omega
              have ha_eq : a1 = a2 := by omega
              rw [ha_eq, hd_eq]
            · omega
            · omega
          refine ⟨a1, d1, hd1, ?_⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact hQ1S h4_in_Q1.1
          · exact hQ1S h4_in_Q1.2.1
          · exact hQ1S h4_in_Q1.2.2.1
          · exact hQ1S h4_in_Q1.2.2.2
          · have : a1 + 4 * (d1 : ℤ) = a2 + 3 * (d2 : ℤ) := by omega
            rw [this]; exact hQ2S (by rw [hQ2eq]; simp)
        · rw [hQ2eq] at u0 u1 u3; simp only [mem_insert, mem_singleton] at u0 u1 u3
          have htr := ordered_triple_in_ap4Z hd2 (by omega) (by omega) u0 u1 u3
          exfalso; apply hQne; rw [hQ1eq, hQ2eq]
          have hd_eq : (d1 : ℤ) = (d2 : ℤ) ∧ a1 = a2 := by rcases htr with h | h | h | h <;> omega
          rw [hd_eq.2, hd_eq.1]
        · rw [hQ2eq] at u0 u2 u3; simp only [mem_insert, mem_singleton] at u0 u2 u3
          have htr := ordered_triple_in_ap4Z hd2 (by omega) (by omega) u0 u2 u3
          exfalso; apply hQne; rw [hQ1eq, hQ2eq]
          have hd_eq : (d1 : ℤ) = (d2 : ℤ) ∧ a1 = a2 := by rcases htr with h | h | h | h <;> omega
          rw [hd_eq.2, hd_eq.1]
      rcases h_five_ap with ⟨b, d, hd, h5sub⟩
      let P5 : Finset ℤ := {b, b + (d : ℤ), b + 2 * (d : ℤ), b + 3 * (d : ℤ), b + 4 * (d : ℤ)}
      have hP5_card : P5.card = 5 := by
        dsimp only [P5]
        rw [card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega),
            card_pair (by omega)]
      have hP5_eq : P5 = S := eq_of_subset_of_card_le h5sub (by omega)
      rw [← hP5_eq]
      refine ⟨⟨b, by simp [P5]⟩, b, d, hd, ?_⟩
      rw [hP5_card]; ext z; simp only [P5, mem_image, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨3, by omega, by omega⟩
        · exact ⟨4, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk5 with rfl | rfl | rfl | rfl | rfl
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; left; omega
        · right; right; right; right; omega
  · rintro ⟨⟨_, a, d, hd, hSeq⟩, hle5⟩
    have hnn := f4Z_nonneg S
    have hr_pos : 1 ≤ S.card := card_pos.mpr hne
    have hSap : S = apRangeZ a d S.card := hSeq
    have hpow2 : (S.powersetCard 2).card = Nat.choose S.card 2 := card_powersetCard 2 S
    have hr_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    have hm0 : ∀ k < S.card, a + (k : ℤ) * (d : ℤ) ∈ S := by
      intro k hk; rw [hSap]; exact mem_apRangeZ_idx a d S.card k hk
    rcases hr_cases with hr1 | hr2 | hr3 | hr4 | hr5
    · unfold f4Z at hnn ⊢; rw [hpow2, hr1] at hnn ⊢
      have hc12 : Nat.choose 1 2 = 0 := rfl; rw [hc12] at hnn ⊢; omega
    · unfold f4Z at hnn ⊢; rw [hpow2, hr2] at hnn ⊢
      have hc22 : Nat.choose 2 2 = 1 := rfl; rw [hc22] at hnn ⊢; omega
    · have hT1 : ({a, a + (d : ℤ), a + 2 * (d : ℤ)} : Finset ℤ) ∈ ap3SubsetsZ S :=
        mk_mem_ap3SubsetsZ hd (by simpa using hm0 0 (by omega))
          (by simpa using hm0 1 (by omega)) (by simpa using hm0 2 (by omega))
      have h3_ge1 : 1 ≤ (ap3SubsetsZ S).card := card_pos.mpr ⟨_, hT1⟩
      unfold f4Z at hnn ⊢; rw [hpow2, hr3] at hnn ⊢
      have hch : Nat.choose 3 2 = 3 := rfl
      rw [hch] at hnn ⊢; omega
    · let T1 : Finset ℤ := {a, a + (d : ℤ), a + 2 * (d : ℤ)}
      let T2 : Finset ℤ := {a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ)}
      have hT1 : T1 ∈ ap3SubsetsZ S :=
        mk_mem_ap3SubsetsZ hd (by simpa using hm0 0 (by omega))
          (by simpa using hm0 1 (by omega)) (by simpa using hm0 2 (by omega))
      have hT2 : T2 ∈ ap3SubsetsZ S := by
        have h := mk_mem_ap3SubsetsZ (S := S) (b := a + (d : ℤ)) (step := d) hd
          (by simpa using hm0 1 (by omega))
          (by have h1 : (a + (d : ℤ)) + (d : ℤ) = a + ((2 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h1]; exact hm0 2 (by omega))
          (by have h2 : (a + (d : ℤ)) + 2 * (d : ℤ) = a + ((3 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h2]; exact hm0 3 (by omega))
        have he1 : (a + (d : ℤ)) + (d : ℤ) = a + 2 * (d : ℤ) := by omega
        have he2 : (a + (d : ℤ)) + 2 * (d : ℤ) = a + 3 * (d : ℤ) := by omega
        rw [he1, he2] at h; exact h
      have hTne : T1 ≠ T2 := fun h => by
        have : a ∈ T2 := h ▸ (by simp [T1]); simp only [T2, mem_insert, mem_singleton] at this; omega
      have h3_ge2 : 2 ≤ (ap3SubsetsZ S).card := by
        rw [← card_pair hTne]
        refine card_le_card (fun z hz => ?_); simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hQ1 : ({a, a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ)} : Finset ℤ) ∈ ap4SubsetsZ S :=
        mk_mem_ap4SubsetsZ hd (by simpa using hm0 0 (by omega))
          (by simpa using hm0 1 (by omega)) (by simpa using hm0 2 (by omega)) (by simpa using hm0 3 (by omega))
      have h4_ge1 : 1 ≤ (ap4SubsetsZ S).card := card_pos.mpr ⟨_, hQ1⟩
      unfold f4Z at hnn ⊢; rw [hpow2, hr4] at hnn ⊢
      have hch : Nat.choose 4 2 = 6 := rfl
      rw [hch] at hnn ⊢; omega
    · let T1 : Finset ℤ := {a, a + (d : ℤ), a + 2 * (d : ℤ)}
      let T2 : Finset ℤ := {a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ)}
      let T3 : Finset ℤ := {a + 2 * (d : ℤ), a + 3 * (d : ℤ), a + 4 * (d : ℤ)}
      let T4 : Finset ℤ := {a, a + 2 * (d : ℤ), a + 4 * (d : ℤ)}
      have hT1 : T1 ∈ ap3SubsetsZ S :=
        mk_mem_ap3SubsetsZ hd (by simpa using hm0 0 (by omega))
          (by simpa using hm0 1 (by omega)) (by simpa using hm0 2 (by omega))
      have hT2 : T2 ∈ ap3SubsetsZ S := by
        have h := mk_mem_ap3SubsetsZ (S := S) (b := a + (d : ℤ)) (step := d) hd
          (by simpa using hm0 1 (by omega))
          (by have h1 : (a + (d : ℤ)) + (d : ℤ) = a + ((2 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h1]; exact hm0 2 (by omega))
          (by have h2 : (a + (d : ℤ)) + 2 * (d : ℤ) = a + ((3 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h2]; exact hm0 3 (by omega))
        have he1 : (a + (d : ℤ)) + (d : ℤ) = a + 2 * (d : ℤ) := by omega
        have he2 : (a + (d : ℤ)) + 2 * (d : ℤ) = a + 3 * (d : ℤ) := by omega
        rw [he1, he2] at h; exact h
      have hT3 : T3 ∈ ap3SubsetsZ S := by
        have h := mk_mem_ap3SubsetsZ (S := S) (b := a + 2 * (d : ℤ)) (step := d) hd
          (by simpa using hm0 2 (by omega))
          (by have h1 : (a + 2 * (d : ℤ)) + (d : ℤ) = a + ((3 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h1]; exact hm0 3 (by omega))
          (by have h2 : (a + 2 * (d : ℤ)) + 2 * (d : ℤ) = a + ((4 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h2]; exact hm0 4 (by omega))
        have he1 : (a + 2 * (d : ℤ)) + (d : ℤ) = a + 3 * (d : ℤ) := by omega
        have he2 : (a + 2 * (d : ℤ)) + 2 * (d : ℤ) = a + 4 * (d : ℤ) := by omega
        rw [he1, he2] at h; exact h
      have hT4 : T4 ∈ ap3SubsetsZ S := by
        have h2d_cast : ((2 * d : ℕ) : ℤ) = 2 * (d : ℤ) := by omega
        have h := mk_mem_ap3SubsetsZ (S := S) (b := a) (step := 2 * d) (by omega)
          (by simpa using hm0 0 (by omega))
          (by have h1 : a + ((2 * d : ℕ) : ℤ) = a + ((2 : ℕ) : ℤ) * (d : ℤ) := by rw [h2d_cast]; simp
              rw [h1]; exact hm0 2 (by omega))
          (by have h2 : a + 2 * ((2 * d : ℕ) : ℤ) = a + ((4 : ℕ) : ℤ) * (d : ℤ) := by rw [h2d_cast]; simp; omega
              rw [h2]; exact hm0 4 (by omega))
        have he1 : a + ((2 * d : ℕ) : ℤ) = a + 2 * (d : ℤ) := by rw [h2d_cast]
        have he2 : a + 2 * ((2 * d : ℕ) : ℤ) = a + 4 * (d : ℤ) := by rw [h2d_cast]; omega
        rw [he1, he2] at h; exact h
      have hne12 : T1 ≠ T2 := fun h => by have : a ∈ T2 := h ▸ (by simp [T1]); simp only [T2, mem_insert, mem_singleton] at this; omega
      have hne13 : T1 ≠ T3 := fun h => by have : a ∈ T3 := h ▸ (by simp [T1]); simp only [T3, mem_insert, mem_singleton] at this; omega
      have hne14 : T1 ≠ T4 := fun h => by have : a + (d : ℤ) ∈ T4 := h ▸ (by simp [T1]); simp only [T4, mem_insert, mem_singleton] at this; omega
      have hne23 : T2 ≠ T3 := fun h => by have : a + (d : ℤ) ∈ T3 := h ▸ (by simp [T2]); simp only [T3, mem_insert, mem_singleton] at this; omega
      have hne24 : T2 ≠ T4 := fun h => by have : a + (d : ℤ) ∈ T4 := h ▸ (by simp [T2]); simp only [T4, mem_insert, mem_singleton] at this; omega
      have hne34 : T3 ≠ T4 := fun h => by have : a + 3 * (d : ℤ) ∈ T4 := h ▸ (by simp [T3]); simp only [T4, mem_insert, mem_singleton] at this; omega
      have h3_ge4 : 4 ≤ (ap3SubsetsZ S).card := by
        have hc4t : ({T1, T2, T3, T4} : Finset (Finset ℤ)).card = 4 := by
          rw [card_insert_of_notMem (by simp [hne12, hne13, hne14]),
              card_insert_of_notMem (by simp [hne23, hne24]),
              card_pair hne34]
        rw [← hc4t]; refine card_le_card (fun z hz => ?_); simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      let Q1 : Finset ℤ := {a, a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ)}
      let Q2 : Finset ℤ := {a + (d : ℤ), a + 2 * (d : ℤ), a + 3 * (d : ℤ), a + 4 * (d : ℤ)}
      have hQ1 : Q1 ∈ ap4SubsetsZ S :=
        mk_mem_ap4SubsetsZ hd (by simpa using hm0 0 (by omega))
          (by simpa using hm0 1 (by omega)) (by simpa using hm0 2 (by omega)) (by simpa using hm0 3 (by omega))
      have hQ2 : Q2 ∈ ap4SubsetsZ S := by
        have h := mk_mem_ap4SubsetsZ (S := S) (b := a + (d : ℤ)) (step := d) hd
          (by simpa using hm0 1 (by omega))
          (by have h1 : (a + (d : ℤ)) + (d : ℤ) = a + ((2 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h1]; exact hm0 2 (by omega))
          (by have h2 : (a + (d : ℤ)) + 2 * (d : ℤ) = a + ((3 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h2]; exact hm0 3 (by omega))
          (by have h3 : (a + (d : ℤ)) + 3 * (d : ℤ) = a + ((4 : ℕ) : ℤ) * (d : ℤ) := by omega
              rw [h3]; exact hm0 4 (by omega))
        have he1 : (a + (d : ℤ)) + (d : ℤ) = a + 2 * (d : ℤ) := by omega
        have he2 : (a + (d : ℤ)) + 2 * (d : ℤ) = a + 3 * (d : ℤ) := by omega
        have he3 : (a + (d : ℤ)) + 3 * (d : ℤ) = a + 4 * (d : ℤ) := by omega
        rw [he1, he2, he3] at h; exact h
      have hQne : Q1 ≠ Q2 := fun h => by
        have : a ∈ Q2 := h ▸ (by simp [Q1]); simp only [Q2, mem_insert, mem_singleton] at this; omega
      have h4_ge2 : 2 ≤ (ap4SubsetsZ S).card := by
        rw [← card_pair hQne]; refine card_le_card (fun z hz => ?_); simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      unfold f4Z at hnn ⊢; rw [hpow2, hr5] at hnn ⊢
      have hch : Nat.choose 5 2 = 10 := rfl
      rw [hch] at hnn ⊢; omega

/-! ### 6. Universal `f4Z` Bilinear Identity over `ℤ` (`Theorem 7`) -/

def coeffZ (F : Finset (Finset ℤ)) (x : Finset ℤ → ℤ) (T : Finset ℤ) : ℤ :=
  sumZ (F.filter (fun A => T ⊆ A)) x

lemma sq_int_nonneg (z : ℤ) : 0 ≤ z * z := by
  rcases le_or_gt 0 z with hz | hz
  · exact Int.mul_nonneg hz hz
  · have h1 : 0 ≤ -z := by omega
    have h2 : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← h2]; exact Int.mul_nonneg h1 h1

lemma sq_int_eq_zero {z : ℤ} (h : z * z = 0) : z = 0 := by
  rcases Int.mul_eq_zero.mp h with hz | hz <;> exact hz

lemma sumZ_sq_coeffZ (F : Finset (Finset ℤ)) (x : Finset ℤ → ℤ) (𝓣 : Finset (Finset ℤ)) :
    sumZ 𝓣 (fun T => coeffZ F x T * coeffZ F x T) =
      sumZ F (fun A => sumZ F (fun B => x A * x B * (((𝓣.filter (fun T => T ⊆ A ∩ B)).card : ℤ)))) := by
  have hexp : ∀ T ∈ 𝓣,
      coeffZ F x T * coeffZ F x T =
        sumZ F (fun A => sumZ F (fun B => if T ⊆ A ∩ B then x A * x B else 0)) := by
    intro T _
    unfold coeffZ
    rw [sumZ_filter, ← sumZ_mul_right]
    refine sumZ_congr (fun A _ => ?_)
    rw [← sumZ_mul_left]
    refine sumZ_congr (fun B _ => ?_)
    by_cases hAB : T ⊆ A ∩ B
    · rcases subset_inter_iff.mp hAB with ⟨hA, hB⟩; simp [hAB, hA, hB]
    · by_cases hA : T ⊆ A
      · have hB : ¬ T ⊆ B := fun hB => hAB (subset_inter hA hB); simp [hAB, hA, hB]
      · simp [hAB, hA]
  rw [sumZ_congr hexp, sumZ_comm]
  refine sumZ_congr (fun A _ => ?_)
  rw [sumZ_comm]
  refine sumZ_congr (fun B _ => ?_)
  rw [← sumZ_filter, sumZ_const, Int.mul_comm]

/-- **Theorem 7 (Universal Exact `f4Z` Bilinear Identity over `ℤ`):**
For any finite family `F` of subsets of `ℤ` and any integer weight vector `x : Finset ℤ → ℤ`,
the `f4Z` Gram quadratic form plus the squared vertex, 3-AP, and 4-AP incidences equals
the squared total weight plus the squared covered-pair incidences. -/
theorem exact_f4Z_bilinear_identity (F : Finset (Finset ℤ)) (x : Finset ℤ → ℤ) :
    sumZ F (fun A => sumZ F (fun B => x A * x B * f4Z (A ∩ B))) +
    sumZ (famUnion F) (fun v => coeffZ F x {v} * coeffZ F x {v}) +
    sumZ (ap3SubsetsZ (famUnion F)) (fun T => coeffZ F x T * coeffZ F x T) +
    sumZ (ap4SubsetsZ (famUnion F)) (fun Q => coeffZ F x Q * coeffZ F x Q) =
    sumZ F x * sumZ F x +
    sumZ (coveredPairs F) (fun e => coeffZ F x e * coeffZ F x e) := by
  set V := famUnion F
  have hsubV : ∀ A ∈ F, A ⊆ V := fun A hAF z hz => mem_biUnion.mpr ⟨A, hAF, hz⟩
  have h0_sq : sumZ F x * sumZ F x =
      sumZ F (fun A => sumZ F (fun B => x A * x B * (1 : ℤ))) := by
    have hsq := sumZ_sq_coeffZ F x ({∅} : Finset (Finset ℤ))
    rw [sumZ_singleton] at hsq
    unfold coeffZ at hsq
    have hemp_filt : F.filter (fun A => (∅ : Finset ℤ) ⊆ A) = F := by ext A; simp
    rw [hemp_filt] at hsq; rw [hsq]
    refine sumZ_congr (fun A _ => sumZ_congr (fun B _ => ?_))
    have hf : (({∅} : Finset (Finset ℤ)).filter (fun T => T ⊆ A ∩ B)) = {∅} := by
      ext T; simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact empty_subset _
    rw [hf, card_singleton]; simp
  have hinj_sing : Set.InjOn (fun v : ℤ => ({v} : Finset ℤ)) (↑V : Set ℤ) :=
    fun _ _ _ _ h => singleton_injective h
  have h1_sq : sumZ V (fun v => coeffZ F x {v} * coeffZ F x {v}) =
      sumZ F (fun A => sumZ F (fun B => x A * x B * ((A ∩ B).card : ℤ))) := by
    rw [← sumZ_image hinj_sing (fun T => coeffZ F x T * coeffZ F x T), sumZ_sq_coeffZ]
    refine sumZ_congr (fun A hAF => sumZ_congr (fun B _ => ?_))
    have hAB_V : A ∩ B ⊆ V := inter_subset_left.trans (hsubV A hAF)
    have hf : ((V.image (fun v => ({v} : Finset ℤ))).filter (fun T => T ⊆ A ∩ B)) =
        (A ∩ B).image (fun v => ({v} : Finset ℤ)) := by
      ext T; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨v, _, rfl⟩, hvAB⟩
        exact ⟨v, singleton_subset_iff.mp hvAB, rfl⟩
      · rintro ⟨v, hvAB, rfl⟩
        exact ⟨⟨v, hAB_V hvAB, rfl⟩, singleton_subset_iff.mpr hvAB⟩
    rw [hf, card_image_of_injOn (fun _ _ _ _ h => singleton_injective h)]
  have h2_sq : sumZ (coveredPairs F) (fun e => coeffZ F x e * coeffZ F x e) =
      sumZ F (fun A => sumZ F (fun B => x A * x B * (((A ∩ B).powersetCard 2).card : ℤ))) := by
    rw [sumZ_sq_coeffZ]
    refine sumZ_congr (fun A hAF => sumZ_congr (fun B _ => ?_))
    have hf : ((coveredPairs F).filter (fun e => e ⊆ A ∩ B)) = (A ∩ B).powersetCard 2 := by
      ext e; simp only [coveredPairs, mem_filter, mem_biUnion, mem_powersetCard]
      exact ⟨fun ⟨⟨_, _, _, he2⟩, heAB⟩ => ⟨heAB, he2⟩,
             fun ⟨heAB, he2⟩ => ⟨⟨A, hAF, heAB.trans inter_subset_left, he2⟩, heAB⟩⟩
    rw [hf]
  have h3_sq : sumZ (ap3SubsetsZ V) (fun T => coeffZ F x T * coeffZ F x T) =
      sumZ F (fun A => sumZ F (fun B => x A * x B * ((ap3SubsetsZ (A ∩ B)).card : ℤ))) := by
    rw [sumZ_sq_coeffZ]
    refine sumZ_congr (fun A hAF => sumZ_congr (fun B _ => ?_))
    have hAB_V : A ∩ B ⊆ V := inter_subset_left.trans (hsubV A hAF)
    have hf : ((ap3SubsetsZ V).filter (fun T => T ⊆ A ∩ B)) = ap3SubsetsZ (A ∩ B) := by
      ext T; simp only [ap3SubsetsZ, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨⟨_, h3⟩, hap⟩, hAB⟩ => ⟨⟨hAB, h3⟩, hap⟩,
             fun ⟨⟨hAB, h3⟩, hap⟩ => ⟨⟨⟨hAB.trans hAB_V, h3⟩, hap⟩, hAB⟩⟩
    rw [hf]
  have h4_sq : sumZ (ap4SubsetsZ V) (fun Q => coeffZ F x Q * coeffZ F x Q) =
      sumZ F (fun A => sumZ F (fun B => x A * x B * ((ap4SubsetsZ (A ∩ B)).card : ℤ))) := by
    rw [sumZ_sq_coeffZ]
    refine sumZ_congr (fun A hAF => sumZ_congr (fun B _ => ?_))
    have hAB_V : A ∩ B ⊆ V := inter_subset_left.trans (hsubV A hAF)
    have hf : ((ap4SubsetsZ V).filter (fun Q => Q ⊆ A ∩ B)) = ap4SubsetsZ (A ∩ B) := by
      ext Q; simp only [ap4SubsetsZ, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨⟨_, h4⟩, hap⟩, hAB⟩ => ⟨⟨hAB, h4⟩, hap⟩,
             fun ⟨⟨hAB, h4⟩, hap⟩ => ⟨⟨⟨hAB.trans hAB_V, h4⟩, hap⟩, hAB⟩⟩
    rw [hf]
  rw [h0_sq, h1_sq, h2_sq, h3_sq, h4_sq]
  rw [← sumZ_add, ← sumZ_add, ← sumZ_add, ← sumZ_add]
  refine sumZ_congr (fun A _ => ?_)
  rw [← sumZ_add, ← sumZ_add, ← sumZ_add, ← sumZ_add]
  refine sumZ_congr (fun B _ => ?_)
  unfold f4Z
  simp only [Int.mul_sub, Int.mul_add]
  omega

/-! ### 7. 7-Set Window Syzygy Basis & Unconditional Short-Intersection `H'`, `S`, and `H''` (`Theorems 8–10`) -/

lemma card_ge_two_of_isLegal_isStarFree {F : Finset (Finset ℤ)}
    (hleg : IsLegal F) (hsf : IsStarFree F) : ∀ A ∈ F, 2 ≤ A.card := by
  intro A hA
  rcases hsf with rfl | hno_center
  · exact False.elim (notMem_empty A hA)
  · have hpos : 1 ≤ A.card := card_pos.mpr (hleg.1 A hA)
    by_contra hlt2
    rcases card_eq_one.mp (by omega : A.card = 1) with ⟨c, rfl⟩
    rcases hno_center c with ⟨B, hB, hcB⟩
    have hne : ({c} : Finset ℤ) ≠ B := fun h => hcB (h ▸ mem_singleton_self c)
    rcases (hleg.2 {c} hA B hB hne).1 with ⟨z, hz⟩
    rw [mem_inter, mem_singleton] at hz
    exact hcB (hz.1 ▸ hz.2)

lemma exists_finset_enum {α : Type*} [DecidableEq α] (s : Finset α) (dflt : α) :
    ∃ g : ℕ → α,
      (Finset.range s.card).image g = s ∧
      Set.InjOn g (↑(Finset.range s.card) : Set ℕ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => dflt, by simp, by simp⟩
  | @insert a t hat ih =>
    rcases ih with ⟨g, himg, hinj⟩
    let g' : ℕ → α := fun k => if k = t.card then a else g k
    have hcard : (insert a t).card = t.card + 1 := card_insert_of_notMem hat
    refine ⟨g', ?_, ?_⟩
    · rw [hcard, range_succ_eq_insert, image_insert]
      have htop : g' t.card = a := by dsimp only [g']; simp
      have hrest : (Finset.range t.card).image g' = (Finset.range t.card).image g := by
        ext x; simp only [mem_image, mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hne : k ≠ t.card := by omega
          exact ⟨k, hk, by dsimp only [g']; simp [hne]⟩
        · rintro ⟨k, hk, rfl⟩
          have hne : k ≠ t.card := by omega
          exact ⟨k, hk, by dsimp only [g']; simp [hne]⟩
      rw [htop, hrest, himg]
    · intro k1 hk1 k2 hk2 heq
      rw [mem_coe, hcard, mem_range] at hk1 hk2; dsimp only [g'] at heq
      by_cases h1 : k1 = t.card <;> by_cases h2 : k2 = t.card
      · omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have hmem : g k2 ∈ t := by rw [← himg]; exact mem_image.mpr ⟨k2, mem_range.mpr (by omega), rfl⟩
        exact False.elim (hat (heq ▸ hmem))
      · simp only [h1, h2, ↓reduceIte] at heq
        have hmem : g k1 ∈ t := by rw [← himg]; exact mem_image.mpr ⟨k1, mem_range.mpr (by omega), rfl⟩
        exact False.elim (hat (heq.symm ▸ hmem))
      · simp only [h1, h2, ↓reduceIte] at heq
        exact hinj (mem_coe.mpr (mem_range.mpr (by omega))) (mem_coe.mpr (mem_range.mpr (by omega))) heq

lemma exists_kernel_vec_of_deficiency_gt_one {F : Finset (Finset ℤ)} (hdef : 1 < deficiency F) :
    ∃ x : Finset ℤ → ℤ,
      (∀ A, A ∉ F → x A = 0) ∧
      (∃ A0 ∈ F, x A0 ≠ 0) ∧
      sumZ F x = 0 ∧
      (∀ e ∈ coveredPairs F, coeffZ F x e = 0) := by
  unfold deficiency at hdef
  have hm_lt_n : (coveredPairs F).card + 1 < F.card := by omega
  rcases card_pos.mp (by omega : 0 < F.card) with ⟨A_dflt, _⟩
  rcases exists_finset_enum F A_dflt with ⟨gF, hgF_img, hgF_inj⟩
  rcases exists_finset_enum (coveredPairs F) ∅ with ⟨gU, hgU_img, _⟩
  set n := F.card
  let M : ℕ → ℕ → ℤ := fun i j => if i = 0 then 1 else if gU (i - 1) ⊆ gF j then 1 else 0
  rcases homogeneous_int_system_nontrivial hm_lt_n M with ⟨y, ⟨j0, hj0_lt, hy_nz⟩, hysol⟩
  let x : Finset ℤ → ℤ := fun A => sumZ ((Finset.range n).filter (fun j => gF j = A)) y
  have hx_eval : ∀ j < n, x (gF j) = y j := by
    intro j hj; dsimp only [x]
    have hfilt : (Finset.range n).filter (fun j' => gF j' = gF j) = {j} := by
      ext j'; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · exact fun ⟨hj', heq⟩ => hgF_inj (mem_coe.mpr (mem_range.mpr hj')) (mem_coe.mpr (mem_range.mpr hj)) heq
      · rintro rfl; exact ⟨hj, rfl⟩
    rw [hfilt, sumZ_singleton]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro A hnotF; dsimp only [x]
    have hemp : (Finset.range n).filter (fun j => gF j = A) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro j hj; rw [mem_filter, mem_range] at hj
      have hmem : gF j ∈ F := by rw [← hgF_img]; exact mem_image.mpr ⟨j, mem_range.mpr hj.1, rfl⟩
      exact hnotF (hj.2 ▸ hmem)
    rw [hemp, sumZ_empty]
  · exact ⟨gF j0, by rw [← hgF_img]; exact mem_image.mpr ⟨j0, mem_range.mpr hj0_lt, rfl⟩,
           by rw [hx_eval j0 hj0_lt]; exact hy_nz⟩
  · rw [← hgF_img, sumZ_image hgF_inj]
    have h0 := hysol 0 (by omega)
    have hcongr : sumZ (Finset.range n) (fun j => x (gF j)) =
        sumZ (Finset.range n) (fun j => M 0 j * y j) := by
      refine sumZ_congr (fun j hj => ?_)
      rw [hx_eval j (mem_range.mp hj)]; dsimp only [M]; simp
    rw [hcongr, h0]
  · intro e he; rw [← hgU_img] at he; rcases mem_image.mp he with ⟨r, hr, rfl⟩; rw [mem_range] at hr
    unfold coeffZ
    rw [sumZ_filter, ← hgF_img, sumZ_image hgF_inj]
    have hr1 := hysol (r + 1) (by omega)
    have hcongr : sumZ (Finset.range n) (fun j => if gU r ⊆ gF j then x (gF j) else 0) =
        sumZ (Finset.range n) (fun j => M (r + 1) j * y j) := by
      refine sumZ_congr (fun j hj => ?_)
      rw [hx_eval j (mem_range.mp hj)]; dsimp only [M]
      have hne0 : r + 1 ≠ 0 := by omega
      have hsub_r : r + 1 - 1 = r := by omega
      simp only [hne0, ↓reduceIte, hsub_r]; split_ifs <;> simp
    rw [hcongr, hr1]

def wL4 (c : ℤ) (d : ℕ) : Finset ℤ := {c - 2 * (d : ℤ), c - (d : ℤ), c, c + (d : ℤ)}
def wR4 (c : ℤ) (d : ℕ) : Finset ℤ := {c - (d : ℤ), c, c + (d : ℤ), c + 2 * (d : ℤ)}
def wM3 (c : ℤ) (d : ℕ) : Finset ℤ := {c - (d : ℤ), c, c + (d : ℤ)}
def wW3 (c : ℤ) (d : ℕ) : Finset ℤ := {c - 2 * (d : ℤ), c, c + 2 * (d : ℤ)}
def wL2 (c : ℤ) (d : ℕ) : Finset ℤ := {c - 2 * (d : ℤ), c}
def wR2 (c : ℤ) (d : ℕ) : Finset ℤ := {c, c + 2 * (d : ℤ)}

def winSupp (c : ℤ) (d : ℕ) : Finset (Finset ℤ) :=
  {fullWindow c d, wL4 c d, wR4 c d, wM3 c d, wW3 c d, wL2 c d, wR2 c d}

def winSyz (c : ℤ) (d : ℕ) (A : Finset ℤ) : ℤ :=
  (if A = fullWindow c d then 1 else 0) - (if A = wL4 c d then 1 else 0)
  - (if A = wR4 c d then 1 else 0) + (if A = wM3 c d then 1 else 0)
  - (if A = wW3 c d then 1 else 0) + (if A = wL2 c d then 1 else 0)
  + (if A = wR2 c d then 1 else 0)

def winInc (c : ℤ) (d : ℕ) (T : Finset ℤ) : ℤ :=
  (if T ⊆ fullWindow c d then 1 else 0) - (if T ⊆ wL4 c d then 1 else 0)
  - (if T ⊆ wR4 c d then 1 else 0) + (if T ⊆ wM3 c d then 1 else 0)
  - (if T ⊆ wW3 c d then 1 else 0) + (if T ⊆ wL2 c d then 1 else 0)
  + (if T ⊆ wR2 c d then 1 else 0)

lemma sum_winSyz_eq_winInc {Ω : Finset (Finset ℤ)} {c : ℤ} {d : ℕ}
    (hsub : winSupp c d ⊆ Ω) (T : Finset ℤ) :
    sumZ Ω (fun A => if T ⊆ A then winSyz c d A else 0) = winInc c d T := by
  have hdelta : ∀ W ∈ Ω, sumZ Ω (fun A => if T ⊆ A ∧ A = W then (1 : ℤ) else 0) = if T ⊆ W then 1 else 0 := by
    intro W hW
    have h1 : ∀ A ∈ Ω, (if T ⊆ A ∧ A = W then (1 : ℤ) else 0) =
        (if A = W then (if T ⊆ W then 1 else 0) else 0) := by
      intro A _; by_cases hAW : A = W
      · rw [hAW]; by_cases hTW : T ⊆ W <;> simp [hTW]
      · simp [hAW]
    rw [sumZ_congr h1, ← sumZ_filter]
    have hsing : Ω.filter (fun A => A = W) = {W} := by
      ext A; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hW, h⟩⟩
    rw [hsing, sumZ_singleton]
  have hlin : ∀ A ∈ Ω,
      (if T ⊆ A then winSyz c d A else 0) =
      ((((((if T ⊆ A ∧ A = fullWindow c d then (1 : ℤ) else 0) -
           (if T ⊆ A ∧ A = wL4 c d then 1 else 0)) -
          (if T ⊆ A ∧ A = wR4 c d then 1 else 0)) +
         (if T ⊆ A ∧ A = wM3 c d then 1 else 0)) -
        (if T ⊆ A ∧ A = wW3 c d then 1 else 0)) +
       (if T ⊆ A ∧ A = wL2 c d then 1 else 0)) +
      (if T ⊆ A ∧ A = wR2 c d then 1 else 0) := by
    intro A _; by_cases hTA : T ⊆ A <;> simp [hTA, winSyz]
  rw [sumZ_congr hlin]
  rw [sumZ_add, sumZ_add, sumZ_sub, sumZ_add, sumZ_sub, sumZ_sub]
  rw [hdelta (fullWindow c d) (hsub (by simp [winSupp])),
      hdelta (wL4 c d) (hsub (by simp [winSupp])),
      hdelta (wR4 c d) (hsub (by simp [winSupp])),
      hdelta (wM3 c d) (hsub (by simp [winSupp])),
      hdelta (wW3 c d) (hsub (by simp [winSupp])),
      hdelta (wL2 c d) (hsub (by simp [winSupp])),
      hdelta (wR2 c d) (hsub (by simp [winSupp]))]
  rfl

lemma sub_fullWindow_all (c : ℤ) (d : ℕ) :
    wL4 c d ⊆ fullWindow c d ∧ wR4 c d ⊆ fullWindow c d ∧
    wM3 c d ⊆ fullWindow c d ∧ wW3 c d ⊆ fullWindow c d ∧
    wL2 c d ⊆ fullWindow c d ∧ wR2 c d ⊆ fullWindow c d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; simp only [wL4, fullWindow, puncturedWindow, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  · intro z hz; simp only [wR4, fullWindow, puncturedWindow, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  · intro z hz; simp only [wM3, fullWindow, puncturedWindow, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  · intro z hz; simp only [wW3, fullWindow, puncturedWindow, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  · intro z hz; simp only [wL2, fullWindow, puncturedWindow, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> simp
  · intro z hz; simp only [wR2, fullWindow, puncturedWindow, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> simp

lemma winInc_eq_zero_of_not_sub {c : ℤ} {d : ℕ} {T : Finset ℤ} (hnot : ¬ T ⊆ fullWindow c d) :
    winInc c d T = 0 := by
  rcases sub_fullWindow_all c d with ⟨h1, h2, h3, h4, h5, h6⟩
  have n1 : ¬ T ⊆ wL4 c d := fun h => hnot (Subset.trans h h1)
  have n2 : ¬ T ⊆ wR4 c d := fun h => hnot (Subset.trans h h2)
  have n3 : ¬ T ⊆ wM3 c d := fun h => hnot (Subset.trans h h3)
  have n4 : ¬ T ⊆ wW3 c d := fun h => hnot (Subset.trans h h4)
  have n5 : ¬ T ⊆ wL2 c d := fun h => hnot (Subset.trans h h5)
  have n6 : ¬ T ⊆ wR2 c d := fun h => hnot (Subset.trans h h6)
  simp [winInc, hnot, n1, n2, n3, n4, n5, n6]



lemma ite1 {P : Prop} [Decidable P] {a b : ℤ} (h : P) : (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

lemma ite0 {P : Prop} [Decidable P] {a b : ℤ} (h : ¬ P) : (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

lemma nsub {T W : Finset ℤ} {x : ℤ} (hxT : x ∈ T) (hxW : x ∉ W) : ¬ T ⊆ W :=
  fun h => hxW (h hxT)

lemma p_sub {x y : ℤ} {W : Finset ℤ} (hx : x ∈ W) (hy : y ∈ W) : ({x, y} : Finset ℤ) ⊆ W := by
  intro z hz; rcases mem_insert.mp hz with rfl | hz2
  · exact hx
  · rw [mem_singleton.mp hz2]; exact hy

lemma t_sub {x y w : ℤ} {W : Finset ℤ} (hx : x ∈ W) (hy : y ∈ W) (hw : w ∈ W) :
    ({x, y, w} : Finset ℤ) ⊆ W := by
  intro z hz; rcases mem_insert.mp hz with rfl | hz2
  · exact hx
  · rcases mem_insert.mp hz2 with rfl | hz3
    · exact hy
    · rw [mem_singleton.mp hz3]; exact hw

lemma p_in1 (x y : ℤ) : x ∈ ({x, y} : Finset ℤ) := mem_insert_self x {y}
lemma p_in2 (x y : ℤ) : y ∈ ({x, y} : Finset ℤ) := mem_insert_of_mem (mem_singleton_self y)
lemma t_in1 (x y z : ℤ) : x ∈ ({x, y, z} : Finset ℤ) := mem_insert_self x {y, z}
lemma t_in2 (x y z : ℤ) : y ∈ ({x, y, z} : Finset ℤ) := mem_insert_of_mem (mem_insert_self y {z})
lemma t_in3 (x y z : ℤ) : z ∈ ({x, y, z} : Finset ℤ) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
lemma q_in1 (x y z w : ℤ) : x ∈ ({x, y, z, w} : Finset ℤ) := mem_insert_self x {y, z, w}
lemma q_in2 (x y z w : ℤ) : y ∈ ({x, y, z, w} : Finset ℤ) := mem_insert_of_mem (mem_insert_self y {z, w})
lemma q_in4 (x y z w : ℤ) : w ∈ ({x, y, z, w} : Finset ℤ) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w)))

lemma win_mems (c : ℤ) {d : ℕ} (hd : 0 < d) :
    (c - 2 * (d : ℤ) ∈ fullWindow c d ∧ c - (d : ℤ) ∈ fullWindow c d ∧ c ∈ fullWindow c d ∧
     c + (d : ℤ) ∈ fullWindow c d ∧ c + 2 * (d : ℤ) ∈ fullWindow c d) ∧
    (c - 2 * (d : ℤ) ∈ wL4 c d ∧ c - (d : ℤ) ∈ wL4 c d ∧ c ∈ wL4 c d ∧
     c + (d : ℤ) ∈ wL4 c d ∧ c + 2 * (d : ℤ) ∉ wL4 c d) ∧
    (c - 2 * (d : ℤ) ∉ wR4 c d ∧ c - (d : ℤ) ∈ wR4 c d ∧ c ∈ wR4 c d ∧
     c + (d : ℤ) ∈ wR4 c d ∧ c + 2 * (d : ℤ) ∈ wR4 c d) ∧
    (c - 2 * (d : ℤ) ∉ wM3 c d ∧ c - (d : ℤ) ∈ wM3 c d ∧ c ∈ wM3 c d ∧
     c + (d : ℤ) ∈ wM3 c d ∧ c + 2 * (d : ℤ) ∉ wM3 c d) ∧
    (c - 2 * (d : ℤ) ∈ wW3 c d ∧ c - (d : ℤ) ∉ wW3 c d ∧ c ∈ wW3 c d ∧
     c + (d : ℤ) ∉ wW3 c d ∧ c + 2 * (d : ℤ) ∈ wW3 c d) ∧
    (c - 2 * (d : ℤ) ∈ wL2 c d ∧ c - (d : ℤ) ∉ wL2 c d ∧ c ∈ wL2 c d ∧
     c + (d : ℤ) ∉ wL2 c d ∧ c + 2 * (d : ℤ) ∉ wL2 c d) ∧
    (c - 2 * (d : ℤ) ∉ wR2 c d ∧ c - (d : ℤ) ∉ wR2 c d ∧ c ∈ wR2 c d ∧
     c + (d : ℤ) ∉ wR2 c d ∧ c + 2 * (d : ℤ) ∈ wR2 c d) := by
  refine ⟨⟨by simp [fullWindow, puncturedWindow], by simp [fullWindow, puncturedWindow],
           by simp [fullWindow, puncturedWindow], by simp [fullWindow, puncturedWindow],
           by simp [fullWindow, puncturedWindow]⟩,
         ⟨by simp [wL4], by simp [wL4], by simp [wL4], by simp [wL4],
           by simp only [wL4, mem_insert, mem_singleton]; omega⟩,
         ⟨by simp only [wR4, mem_insert, mem_singleton]; omega,
           by simp [wR4], by simp [wR4], by simp [wR4], by simp [wR4]⟩,
         ⟨by simp only [wM3, mem_insert, mem_singleton]; omega,
           by simp [wM3], by simp [wM3], by simp [wM3],
           by simp only [wM3, mem_insert, mem_singleton]; omega⟩,
         ⟨by simp [wW3], by simp only [wW3, mem_insert, mem_singleton]; omega,
           by simp [wW3], by simp only [wW3, mem_insert, mem_singleton]; omega, by simp [wW3]⟩,
         ⟨by simp [wL2], by simp only [wL2, mem_insert, mem_singleton]; omega,
           by simp [wL2], by simp only [wL2, mem_insert, mem_singleton]; omega,
           by simp only [wL2, mem_insert, mem_singleton]; omega⟩,
         ⟨by simp only [wR2, mem_insert, mem_singleton]; omega,
           by simp only [wR2, mem_insert, mem_singleton]; omega, by simp [wR2],
           by simp only [wR2, mem_insert, mem_singleton]; omega, by simp [wR2]⟩⟩

lemma winInc_p01 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c - (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨f0, f1, _, _, _⟩, ⟨l0, l1, _, _, _⟩, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨b0, _, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f0 f1), ite1 (p_sub l0 l1), ite0 (nsub (p_in1 _ _) r0),
      ite0 (nsub (p_in1 _ _) m0), ite0 (nsub (p_in2 _ _) w1),
      ite0 (nsub (p_in2 _ _) a1), ite0 (nsub (p_in1 _ _) b0)]
  rfl

lemma winInc_p02 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c} = 0 := by
  rcases win_mems c hd with ⟨⟨f0, _, f2, _, _⟩, ⟨l0, _, l2, _, _⟩, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨w0, _, w2, _, _⟩, ⟨a0, _, a2, _, _⟩, ⟨b0, _, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f0 f2), ite1 (p_sub l0 l2), ite0 (nsub (p_in1 _ _) r0),
      ite0 (nsub (p_in1 _ _) m0), ite1 (p_sub w0 w2),
      ite1 (p_sub a0 a2), ite0 (nsub (p_in1 _ _) b0)]
  rfl

lemma winInc_p03 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c + (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨f0, _, _, f3, _⟩, ⟨l0, _, _, l3, _⟩, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨_, _, _, w3, _⟩, ⟨_, _, _, a3, _⟩, ⟨b0, _, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f0 f3), ite1 (p_sub l0 l3), ite0 (nsub (p_in1 _ _) r0),
      ite0 (nsub (p_in1 _ _) m0), ite0 (nsub (p_in2 _ _) w3),
      ite0 (nsub (p_in2 _ _) a3), ite0 (nsub (p_in1 _ _) b0)]
  rfl

lemma winInc_p04 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨f0, _, _, _, f4⟩, ⟨_, _, _, _, l4⟩, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨w0, _, _, _, w4⟩, ⟨_, _, _, _, a4⟩, ⟨b0, _, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f0 f4), ite0 (nsub (p_in2 _ _) l4), ite0 (nsub (p_in1 _ _) r0),
      ite0 (nsub (p_in1 _ _) m0), ite1 (p_sub w0 w4),
      ite0 (nsub (p_in2 _ _) a4), ite0 (nsub (p_in1 _ _) b0)]
  rfl

lemma winInc_p12 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - (d : ℤ), c} = 0 := by
  rcases win_mems c hd with ⟨⟨_, f1, f2, _, _⟩, ⟨_, l1, l2, _, _⟩, ⟨_, r1, r2, _, _⟩, ⟨_, m1, m2, _, _⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨_, b1, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f1 f2), ite1 (p_sub l1 l2), ite1 (p_sub r1 r2),
      ite1 (p_sub m1 m2), ite0 (nsub (p_in1 _ _) w1),
      ite0 (nsub (p_in1 _ _) a1), ite0 (nsub (p_in1 _ _) b1)]
  rfl

lemma winInc_p13 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - (d : ℤ), c + (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, f1, _, f3, _⟩, ⟨_, l1, _, l3, _⟩, ⟨_, r1, _, r3, _⟩, ⟨_, m1, _, m3, _⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨_, b1, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f1 f3), ite1 (p_sub l1 l3), ite1 (p_sub r1 r3),
      ite1 (p_sub m1 m3), ite0 (nsub (p_in1 _ _) w1),
      ite0 (nsub (p_in1 _ _) a1), ite0 (nsub (p_in1 _ _) b1)]
  rfl

lemma winInc_p14 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - (d : ℤ), c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, f1, _, _, f4⟩, ⟨_, _, _, _, l4⟩, ⟨_, r1, _, _, r4⟩, ⟨_, _, _, _, m4⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨_, b1, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f1 f4), ite0 (nsub (p_in2 _ _) l4), ite1 (p_sub r1 r4),
      ite0 (nsub (p_in2 _ _) m4), ite0 (nsub (p_in1 _ _) w1),
      ite0 (nsub (p_in1 _ _) a1), ite0 (nsub (p_in1 _ _) b1)]
  rfl

lemma winInc_p23 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c, c + (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, _, f2, f3, _⟩, ⟨_, _, l2, l3, _⟩, ⟨_, _, r2, r3, _⟩, ⟨_, _, m2, m3, _⟩, ⟨_, _, _, w3, _⟩, ⟨_, _, _, a3, _⟩, ⟨_, _, _, b3, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f2 f3), ite1 (p_sub l2 l3), ite1 (p_sub r2 r3),
      ite1 (p_sub m2 m3), ite0 (nsub (p_in2 _ _) w3),
      ite0 (nsub (p_in2 _ _) a3), ite0 (nsub (p_in2 _ _) b3)]
  rfl

lemma winInc_p24 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c, c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, _, f2, _, f4⟩, ⟨_, _, _, _, l4⟩, ⟨_, _, r2, _, r4⟩, ⟨_, _, _, _, m4⟩, ⟨_, _, w2, _, w4⟩, ⟨_, _, _, _, a4⟩, ⟨_, _, b2, _, b4⟩⟩
  unfold winInc
  rw [ite1 (p_sub f2 f4), ite0 (nsub (p_in2 _ _) l4), ite1 (p_sub r2 r4),
      ite0 (nsub (p_in2 _ _) m4), ite1 (p_sub w2 w4),
      ite0 (nsub (p_in2 _ _) a4), ite1 (p_sub b2 b4)]
  rfl

lemma winInc_p34 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c + (d : ℤ), c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, _, _, f3, f4⟩, ⟨_, _, _, _, l4⟩, ⟨_, _, _, r3, r4⟩, ⟨_, _, _, _, m4⟩, ⟨_, _, _, w3, _⟩, ⟨_, _, _, a3, _⟩, ⟨_, _, _, b3, _⟩⟩
  unfold winInc
  rw [ite1 (p_sub f3 f4), ite0 (nsub (p_in2 _ _) l4), ite1 (p_sub r3 r4),
      ite0 (nsub (p_in2 _ _) m4), ite0 (nsub (p_in1 _ _) w3),
      ite0 (nsub (p_in1 _ _) a3), ite0 (nsub (p_in1 _ _) b3)]
  rfl

lemma winInc_t012 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c - (d : ℤ), c} = 0 := by
  rcases win_mems c hd with ⟨⟨f0, f1, f2, _, _⟩, ⟨l0, l1, l2, _, _⟩, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨b0, _, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (t_sub f0 f1 f2), ite1 (t_sub l0 l1 l2), ite0 (nsub (t_in1 _ _ _) r0),
      ite0 (nsub (t_in1 _ _ _) m0), ite0 (nsub (t_in2 _ _ _) w1),
      ite0 (nsub (t_in2 _ _ _) a1), ite0 (nsub (t_in1 _ _ _) b0)]
  rfl

lemma winInc_t123 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - (d : ℤ), c, c + (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, f1, f2, f3, _⟩, ⟨_, l1, l2, l3, _⟩, ⟨_, r1, r2, r3, _⟩, ⟨_, m1, m2, m3, _⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨_, b1, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (t_sub f1 f2 f3), ite1 (t_sub l1 l2 l3), ite1 (t_sub r1 r2 r3),
      ite1 (t_sub m1 m2 m3), ite0 (nsub (t_in1 _ _ _) w1),
      ite0 (nsub (t_in1 _ _ _) a1), ite0 (nsub (t_in1 _ _ _) b1)]
  rfl

lemma winInc_t234 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c, c + (d : ℤ), c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨_, _, f2, f3, f4⟩, ⟨_, _, _, _, l4⟩, ⟨_, _, r2, r3, r4⟩, ⟨_, _, _, _, m4⟩, ⟨_, _, _, w3, _⟩, ⟨_, _, _, a3, _⟩, ⟨_, _, _, b3, _⟩⟩
  unfold winInc
  rw [ite1 (t_sub f2 f3 f4), ite0 (nsub (t_in3 _ _ _) l4), ite1 (t_sub r2 r3 r4),
      ite0 (nsub (t_in3 _ _ _) m4), ite0 (nsub (t_in2 _ _ _) w3),
      ite0 (nsub (t_in2 _ _ _) a3), ite0 (nsub (t_in2 _ _ _) b3)]
  rfl

lemma winInc_t024 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c, c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨⟨f0, _, f2, _, f4⟩, ⟨_, _, _, _, l4⟩, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨w0, _, w2, _, w4⟩, ⟨_, _, _, _, a4⟩, ⟨b0, _, _, _, _⟩⟩
  unfold winInc
  rw [ite1 (t_sub f0 f2 f4), ite0 (nsub (t_in3 _ _ _) l4), ite0 (nsub (t_in1 _ _ _) r0),
      ite0 (nsub (t_in1 _ _ _) m0), ite1 (t_sub w0 w2 w4),
      ite0 (nsub (t_in3 _ _ _) a4), ite0 (nsub (t_in1 _ _ _) b0)]
  rfl

lemma winInc_q0123 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - 2 * (d : ℤ), c - (d : ℤ), c, c + (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨_, _, ⟨r0, _, _, _, _⟩, ⟨m0, _, _, _, _⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨b0, _, _, _, _⟩⟩
  have sW : ({c - 2 * (d : ℤ), c - (d : ℤ), c, c + (d : ℤ)} : Finset ℤ) ⊆ fullWindow c d := (sub_fullWindow_all c d).1
  have sL4 : ({c - 2 * (d : ℤ), c - (d : ℤ), c, c + (d : ℤ)} : Finset ℤ) ⊆ wL4 c d := Subset.rfl
  unfold winInc
  rw [ite1 sW, ite1 sL4, ite0 (nsub (q_in1 _ _ _ _) r0),
      ite0 (nsub (q_in1 _ _ _ _) m0), ite0 (nsub (q_in2 _ _ _ _) w1),
      ite0 (nsub (q_in2 _ _ _ _) a1), ite0 (nsub (q_in1 _ _ _ _) b0)]
  rfl

lemma winInc_q1234 {c : ℤ} {d : ℕ} (hd : 0 < d) : winInc c d {c - (d : ℤ), c, c + (d : ℤ), c + 2 * (d : ℤ)} = 0 := by
  rcases win_mems c hd with ⟨_, ⟨_, _, _, _, l4⟩, _, ⟨_, _, _, _, m4⟩, ⟨_, w1, _, _, _⟩, ⟨_, a1, _, _, _⟩, ⟨_, b1, _, _, _⟩⟩
  have sW : ({c - (d : ℤ), c, c + (d : ℤ), c + 2 * (d : ℤ)} : Finset ℤ) ⊆ fullWindow c d := (sub_fullWindow_all c d).2.1
  have sR4 : ({c - (d : ℤ), c, c + (d : ℤ), c + 2 * (d : ℤ)} : Finset ℤ) ⊆ wR4 c d := Subset.rfl
  unfold winInc
  rw [ite1 sW, ite0 (nsub (q_in4 _ _ _ _) l4), ite1 sR4,
      ite0 (nsub (q_in4 _ _ _ _) m4), ite0 (nsub (q_in1 _ _ _ _) w1),
      ite0 (nsub (q_in1 _ _ _ _) a1), ite0 (nsub (q_in1 _ _ _ _) b1)]
  rfl

lemma mem_fullWindow_bounds {c x : ℤ} {d : ℕ} (hx : x ∈ fullWindow c d) :
    c - 2 * (d : ℤ) ≤ x ∧ x ≤ c + 2 * (d : ℤ) := by
  simp only [fullWindow, puncturedWindow, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

lemma winInc_eq_zero_of_pair {c : ℤ} {d : ℕ} (hd : 0 < d) {T : Finset ℤ} (hT2 : T.card = 2) :
    winInc c d T = 0 := by
  by_cases hsub : T ⊆ fullWindow c d
  · rcases card_eq_two.mp hT2 with ⟨u', v', huv', rfl⟩
    obtain ⟨u, v, hlt, hpair_eq⟩ : ∃ u v : ℤ, u < v ∧ ({u', v'} : Finset ℤ) = {u, v} := by
      rcases lt_or_gt_of_ne huv' with h | h
      · exact ⟨u', v', h, rfl⟩
      · exact ⟨v', u', h, pair_comm u' v'⟩
    rw [hpair_eq] at hsub ⊢
    have hu : u ∈ fullWindow c d := hsub (by simp)
    have hv : v ∈ fullWindow c d := hsub (by simp)
    simp only [fullWindow, puncturedWindow, mem_insert, mem_singleton] at hu hv
    rcases hu with hu | hu | hu | hu | hu
    · rcases hv with hv | hv | hv | hv | hv
      · omega
      · omega
      · omega
      · rw [hu, hv]; exact winInc_p23 hd
      · rw [hu, hv]; exact winInc_p24 hd
    · rcases hv with hv | hv | hv | hv | hv
      · rw [hu, hv]; exact winInc_p02 hd
      · omega
      · rw [hu, hv]; exact winInc_p01 hd
      · rw [hu, hv]; exact winInc_p03 hd
      · rw [hu, hv]; exact winInc_p04 hd
    · rcases hv with hv | hv | hv | hv | hv
      · rw [hu, hv]; exact winInc_p12 hd
      · omega
      · omega
      · rw [hu, hv]; exact winInc_p13 hd
      · rw [hu, hv]; exact winInc_p14 hd
    · rcases hv with hv | hv | hv | hv | hv
      · omega
      · omega
      · omega
      · omega
      · rw [hu, hv]; exact winInc_p34 hd
    · rcases hv with hv | hv | hv | hv | hv <;> omega
  · exact winInc_eq_zero_of_not_sub hsub

lemma winInc_eq_zero_of_isAP3Z {c : ℤ} {d : ℕ} (hd : 0 < d) {T : Finset ℤ} (hT3 : IsAP3Z T) :
    winInc c d T = 0 := by
  by_cases hsub : T ⊆ fullWindow c d
  · rcases hT3 with ⟨a, s, hs, rfl⟩
    have hm0 : a ∈ fullWindow c d := hsub (by simp)
    have hm1 : a + (s : ℤ) ∈ fullWindow c d := hsub (by simp)
    have hm2 : a + 2 * (s : ℤ) ∈ fullWindow c d := hsub (by simp)
    have hb2 := (mem_fullWindow_bounds hm2).2
    simp only [fullWindow, puncturedWindow, mem_insert, mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 | h0 | h0 | h0
    · have hs_eq : (s : ℤ) = (d : ℤ) := by rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
      rw [h0, hs_eq]; exact winInc_t234 hd
    · have hs_cases : (s : ℤ) = (d : ℤ) ∨ (s : ℤ) = 2 * (d : ℤ) := by
        rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
      rcases hs_cases with hs1 | hs2
      · have e1 : c - 2 * (d : ℤ) + (d : ℤ) = c - (d : ℤ) := by omega
        have e2 : c - 2 * (d : ℤ) + 2 * (d : ℤ) = c := by omega
        rw [h0, hs1, e1, e2]; exact winInc_t012 hd
      · have e1 : c - 2 * (d : ℤ) + 2 * (d : ℤ) = c := by omega
        have e2 : c - 2 * (d : ℤ) + 2 * (2 * (d : ℤ)) = c + 2 * (d : ℤ) := by omega
        rw [h0, hs2, e1, e2]; exact winInc_t024 hd
    · have hs_eq : (s : ℤ) = (d : ℤ) := by rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
      have e1 : c - (d : ℤ) + (d : ℤ) = c := by omega
      have e2 : c - (d : ℤ) + 2 * (d : ℤ) = c + (d : ℤ) := by omega
      rw [h0, hs_eq, e1, e2]; exact winInc_t123 hd
    · rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
  · exact winInc_eq_zero_of_not_sub hsub

lemma winInc_eq_zero_of_isAP4Z {c : ℤ} {d : ℕ} (hd : 0 < d) {Q : Finset ℤ} (hQ4 : IsAP4Z Q) :
    winInc c d Q = 0 := by
  by_cases hsub : Q ⊆ fullWindow c d
  · rcases hQ4 with ⟨a, s, hs, rfl⟩
    have hm0 : a ∈ fullWindow c d := hsub (by simp)
    have hm1 : a + (s : ℤ) ∈ fullWindow c d := hsub (by simp)
    have hm3 : a + 3 * (s : ℤ) ∈ fullWindow c d := hsub (by simp)
    have hb3 := (mem_fullWindow_bounds hm3).2
    simp only [fullWindow, puncturedWindow, mem_insert, mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 | h0 | h0 | h0
    · rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
    · have hs_eq : (s : ℤ) = (d : ℤ) := by rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
      have e1 : c - 2 * (d : ℤ) + (d : ℤ) = c - (d : ℤ) := by omega
      have e2 : c - 2 * (d : ℤ) + 2 * (d : ℤ) = c := by omega
      have e3 : c - 2 * (d : ℤ) + 3 * (d : ℤ) = c + (d : ℤ) := by omega
      rw [h0, hs_eq, e1, e2, e3]; exact winInc_q0123 hd
    · have hs_eq : (s : ℤ) = (d : ℤ) := by rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
      have e1 : c - (d : ℤ) + (d : ℤ) = c := by omega
      have e2 : c - (d : ℤ) + 2 * (d : ℤ) = c + (d : ℤ) := by omega
      have e3 : c - (d : ℤ) + 3 * (d : ℤ) = c + 2 * (d : ℤ) := by omega
      rw [h0, hs_eq, e1, e2, e3]; exact winInc_q1234 hd
    · rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hm1 with h1 | h1 | h1 | h1 | h1 <;> omega
  · exact winInc_eq_zero_of_not_sub hsub

lemma fullWindow_card (c : ℤ) {d : ℕ} (hd : 0 < d) : (fullWindow c d).card = 5 := by
  unfold fullWindow
  have hc_not : c ∉ puncturedWindow c d := by simp only [puncturedWindow, mem_insert, mem_singleton]; omega
  rw [card_insert_of_notMem hc_not, puncturedWindow_card c hd]

lemma wL2_card (c : ℤ) {d : ℕ} (hd : 0 < d) : (wL2 c d).card = 2 := by
  unfold wL2; exact card_pair (by omega)

lemma wR2_card (c : ℤ) {d : ℕ} (hd : 0 < d) : (wR2 c d).card = 2 := by
  unfold wR2; exact card_pair (by omega)

lemma winSupp_cards_and_ap (c : ℤ) {d : ℕ} (hd : 0 < d) :
    (wL4 c d).card = 4 ∧ IsAP4Z (wL4 c d) ∧
    (wR4 c d).card = 4 ∧ IsAP4Z (wR4 c d) ∧
    (wM3 c d).card = 3 ∧ IsAP3Z (wM3 c d) ∧
    (wW3 c d).card = 3 ∧ IsAP3Z (wW3 c d) ∧
    (wL2 c d).card = 2 ∧ (wR2 c d).card = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, wL2_card c hd, wR2_card c hd⟩
  · unfold wL4; rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  · refine ⟨c - 2 * (d : ℤ), d, hd, ?_⟩; unfold wL4
    have h1 : c - 2 * (d : ℤ) + (d : ℤ) = c - (d : ℤ) := by omega
    have h2 : c - 2 * (d : ℤ) + 2 * (d : ℤ) = c := by omega
    have h3 : c - 2 * (d : ℤ) + 3 * (d : ℤ) = c + (d : ℤ) := by omega
    rw [h1, h2, h3]
  · unfold wR4; rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  · refine ⟨c - (d : ℤ), d, hd, ?_⟩; unfold wR4
    have h1 : c - (d : ℤ) + (d : ℤ) = c := by omega
    have h2 : c - (d : ℤ) + 2 * (d : ℤ) = c + (d : ℤ) := by omega
    have h3 : c - (d : ℤ) + 3 * (d : ℤ) = c + 2 * (d : ℤ) := by omega
    rw [h1, h2, h3]
  · unfold wM3; rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  · refine ⟨c - (d : ℤ), d, hd, ?_⟩; unfold wM3
    have h1 : c - (d : ℤ) + (d : ℤ) = c := by omega
    have h2 : c - (d : ℤ) + 2 * (d : ℤ) = c + (d : ℤ) := by omega
    rw [h1, h2]
  · unfold wW3; rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  · refine ⟨c - 2 * (d : ℤ), 2 * d, by omega, ?_⟩; unfold wW3
    have h2d_cast : ((2 * d : ℕ) : ℤ) = 2 * (d : ℤ) := by omega
    have h1 : c - 2 * (d : ℤ) + ((2 * d : ℕ) : ℤ) = c := by rw [h2d_cast]; omega
    have h2 : c - 2 * (d : ℤ) + 2 * ((2 * d : ℕ) : ℤ) = c + 2 * (d : ℤ) := by rw [h2d_cast]; omega
    rw [h1, h2]

lemma isAP3Z_of_isAP_card_three {S : Finset ℤ} (hap : IsAP S) (hc3 : S.card = 3) : IsAP3Z S := by
  rcases hap with ⟨_, a, d, hd, hSeq⟩; rw [hc3] at hSeq; refine ⟨a, d, hd, ?_⟩
  rw [hSeq]; ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩

lemma isAP4Z_of_isAP_card_four {S : Finset ℤ} (hap : IsAP S) (hc4 : S.card = 4) : IsAP4Z S := by
  rcases hap with ⟨_, a, d, hd, hSeq⟩; rw [hc4] at hSeq; refine ⟨a, d, hd, ?_⟩
  rw [hSeq]; ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩

lemma eq_fullWindow_of_isAP_card_five {S : Finset ℤ} (hap : IsAP S) (hc5 : S.card = 5) :
    ∃ (c : ℤ) (d : ℕ), 0 < d ∧ S = fullWindow c d := by
  rcases hap with ⟨_, a, d, hd, hSeq⟩; rw [hc5] at hSeq; refine ⟨a + 2 * (d : ℤ), d, hd, ?_⟩
  rw [hSeq]; ext z; simp only [fullWindow, puncturedWindow, mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk5 with rfl | rfl | rfl | rfl | rfl
    · right; left; omega
    · right; right; left; omega
    · left; omega
    · right; right; right; left; omega
    · right; right; right; right; omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨4, by omega, by omega⟩

lemma fullWindow_inj {c1 c2 : ℤ} {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (heq : fullWindow c1 d1 = fullWindow c2 d2) : c1 = c2 ∧ d1 = d2 := by
  have hL1 : c1 - 2 * (d1 : ℤ) ∈ fullWindow c2 d2 := by rw [← heq]; simp [fullWindow, puncturedWindow]
  have hR1 : c1 + 2 * (d1 : ℤ) ∈ fullWindow c2 d2 := by rw [← heq]; simp [fullWindow, puncturedWindow]
  have hL2 : c2 - 2 * (d2 : ℤ) ∈ fullWindow c1 d1 := by rw [heq]; simp [fullWindow, puncturedWindow]
  have hR2 : c2 + 2 * (d2 : ℤ) ∈ fullWindow c1 d1 := by rw [heq]; simp [fullWindow, puncturedWindow]
  simp only [fullWindow, puncturedWindow, mem_insert, mem_singleton] at hL1 hR1 hL2 hR2
  have hle1 : c2 - 2 * (d2 : ℤ) ≤ c1 - 2 * (d1 : ℤ) := by rcases hL1 with h | h | h | h | h <;> omega
  have hle2 : c1 - 2 * (d1 : ℤ) ≤ c2 - 2 * (d2 : ℤ) := by rcases hL2 with h | h | h | h | h <;> omega
  have hge1 : c1 + 2 * (d1 : ℤ) ≤ c2 + 2 * (d2 : ℤ) := by rcases hR1 with h | h | h | h | h <;> omega
  have hge2 : c2 + 2 * (d2 : ℤ) ≤ c1 + 2 * (d1 : ℤ) := by rcases hR2 with h | h | h | h | h <;> omega
  omega

lemma act_sum_winSyz_eq_at {Act : Finset (ℤ × ℕ)} (w : ℤ × ℕ → ℤ) {W : Finset ℤ}
    {p0 : ℤ × ℕ} (hp0 : p0 ∈ Act)
    (h1 : winSyz p0.1 p0.2 W = 1)
    (h0 : ∀ p ∈ Act, p ≠ p0 → winSyz p.1 p.2 W = 0) :
    sumZ Act (fun p => w p * winSyz p.1 p.2 W) = w p0 := by
  have hterm : ∀ p ∈ Act, w p * winSyz p.1 p.2 W = if p = p0 then w p0 else 0 := by
    intro p hp
    by_cases hp_eq : p = p0
    · rw [hp_eq, h1, Int.mul_one]; simp
    · rw [h0 p hp hp_eq, Int.mul_zero]; simp [hp_eq]
  rw [sumZ_congr hterm, ← sumZ_filter]
  have hs : Act.filter (fun p => p = p0) = {p0} := by
    ext p; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hp0, h⟩⟩
  rw [hs, sumZ_singleton]

lemma winSyz_on_card2 {c : ℤ} {d : ℕ} (hd : 0 < d) {W : Finset ℤ} (hW2 : W.card = 2) :
    winSyz c d W = (if W = wL2 c d then 1 else 0) + (if W = wR2 c d then 1 else 0) := by
  rcases winSupp_cards_and_ap c hd with ⟨cL4, _, cR4, _, cM3, _, cW3, _, _, _⟩
  have hcW : (fullWindow c d).card = 5 := fullWindow_card c hd
  have nF : W ≠ fullWindow c d := fun h => by have := congrArg Finset.card h; omega
  have nL4 : W ≠ wL4 c d := fun h => by have := congrArg Finset.card h; omega
  have nR4 : W ≠ wR4 c d := fun h => by have := congrArg Finset.card h; omega
  have nM3 : W ≠ wM3 c d := fun h => by have := congrArg Finset.card h; omega
  have nW3 : W ≠ wW3 c d := fun h => by have := congrArg Finset.card h; omega
  dsimp only [winSyz]; simp [nF, nL4, nR4, nM3, nW3]

lemma winSyz_on_card3 {c : ℤ} {d : ℕ} (hd : 0 < d) {W : Finset ℤ} (hW3 : W.card = 3) :
    winSyz c d W = (if W = wM3 c d then 1 else 0) - (if W = wW3 c d then 1 else 0) := by
  rcases winSupp_cards_and_ap c hd with ⟨cL4, _, cR4, _, _, _, _, _, cL2, cR2⟩
  have hcW : (fullWindow c d).card = 5 := fullWindow_card c hd
  have nF : W ≠ fullWindow c d := fun h => by have := congrArg Finset.card h; omega
  have nL4 : W ≠ wL4 c d := fun h => by have := congrArg Finset.card h; omega
  have nR4 : W ≠ wR4 c d := fun h => by have := congrArg Finset.card h; omega
  have nL2 : W ≠ wL2 c d := fun h => by have := congrArg Finset.card h; omega
  have nR2 : W ≠ wR2 c d := fun h => by have := congrArg Finset.card h; omega
  dsimp only [winSyz]; simp [nF, nL4, nR4, nL2, nR2]

lemma winSyz_on_card5 {c : ℤ} {d : ℕ} (hd : 0 < d) {W : Finset ℤ} (hW5 : W.card = 5) :
    winSyz c d W = if W = fullWindow c d then 1 else 0 := by
  rcases winSupp_cards_and_ap c hd with ⟨cL4, _, cR4, _, cM3, _, cW3, _, cL2, cR2⟩
  have nL4 : W ≠ wL4 c d := fun h => by have := congrArg Finset.card h; omega
  have nR4 : W ≠ wR4 c d := fun h => by have := congrArg Finset.card h; omega
  have nM3 : W ≠ wM3 c d := fun h => by have := congrArg Finset.card h; omega
  have nW3 : W ≠ wW3 c d := fun h => by have := congrArg Finset.card h; omega
  have nL2 : W ≠ wL2 c d := fun h => by have := congrArg Finset.card h; omega
  have nR2 : W ≠ wR2 c d := fun h => by have := congrArg Finset.card h; omega
  dsimp only [winSyz]; simp [nL4, nR4, nM3, nW3, nL2, nR2]


end
end Erdos272ShortInt
end

section
/-!
Extra incidence columns for long intersections. The bilinear identity and definitions
come from Alp Albayrak, https://doi.org/10.5281/zenodo.25345599 (CC BY 4.0).
The certificate, residual argument and pivot condition extend the short case.
-/
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section

/-- Repeated entries give the corresponding column an integer weight. -/
def hits (Q : List (Finset ℤ)) (A : Finset ℤ) : ℤ :=
  (Q.map fun T => if T ⊆ A then (1 : ℤ) else 0).sum

/-- The off-diagonal must be represented exactly. A large row of zero residual
must have a pivot that occurs only in larger zero-residual rows besides itself. -/
def TraceCertificate (F : Finset (Finset ℤ)) (Q : List (Finset ℤ)) : Prop :=
  (∀ T ∈ Q, 6 ≤ T.card) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → f4Z (A ∩ B) = hits Q (A ∩ B)) ∧
  (∀ A ∈ F, hits Q A ≤ f4Z A) ∧
  (∀ A ∈ F, 6 ≤ A.card → f4Z A = hits Q A → ∃ T ∈ Q, T ⊆ A ∧
    ∀ B ∈ F, T ⊆ B → f4Z B = hits Q B → B ≠ A → A.card < B.card)

def mass (F : Finset (Finset ℤ)) (x : Finset ℤ → ℤ) (Q : List (Finset ℤ)) : ℤ :=
  (Q.map fun T => coeffZ F x T * coeffZ F x T).sum

lemma mass_properties (F : Finset (Finset ℤ)) (x : Finset ℤ → ℤ) (Q : List (Finset ℤ)) :
    0 ≤ mass F x Q ∧ (mass F x Q = 0 → ∀ T ∈ Q, coeffZ F x T = 0) := by
  induction Q with
  | nil => simp [mass]
  | cons T Q ih =>
    have e : mass F x (T :: Q) = coeffZ F x T * coeffZ F x T + mass F x Q := by
      simp [mass]
    have h := sq_int_nonneg (coeffZ F x T)
    constructor
    · omega
    intro h0 U hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact sq_int_eq_zero (by omega)
    · exact ih.2 (by omega) U hu

lemma hits_empty_of_small {Q : List (Finset ℤ)} {A : Finset ℤ}
    (hQ : ∀ T ∈ Q, 6 ≤ T.card) (hA : A.card ≤ 5) : hits Q A = 0 := by
  induction Q with
  | nil => rfl
  | cons T Q ih =>
    have hn : ¬ T ⊆ A := fun h => by
      have := hQ T (by simp)
      have := card_le_card h
      omega
    have t := ih (fun U hu => hQ U (by simp [hu]))
    simp [hits, hn] at t ⊢
    exact t

lemma mass_gram (F : Finset (Finset ℤ)) (x : Finset ℤ → ℤ) (Q : List (Finset ℤ)) :
    mass F x Q = sumZ F (fun A => sumZ F (fun B => x A * x B * hits Q (A ∩ B))) := by
  induction Q with
  | nil =>
    simp only [mass, hits, List.map_nil, List.sum_nil, mul_zero, sumZ_zero]
  | cons T Q ih =>
    have e : mass F x (T :: Q) = coeffZ F x T * coeffZ F x T + mass F x Q := by
      simp [mass]
    have hs := sumZ_sq_coeffZ F x {T}
    rw [sumZ_singleton] at hs
    rw [e, hs, ih, ← sumZ_add]
    refine sumZ_congr fun A _ => ?_
    rw [← sumZ_add]
    refine sumZ_congr fun B _ => ?_
    rw [← mul_add]
    have fil : ({T} : Finset (Finset ℤ)).filter (fun U => U ⊆ A ∩ B) =
        (if T ⊆ A ∩ B then {T} else ∅) := by
      by_cases ht : T ⊆ A ∩ B
      · rw [if_pos ht]
        ext U
        simp only [mem_filter, mem_singleton]
        exact ⟨And.left, fun e => ⟨e, e.symm ▸ ht⟩⟩
      · rw [if_neg ht]
        apply eq_empty_iff_forall_notMem.mpr
        intro U mu
        obtain ⟨hU, hsub⟩ := mem_filter.mp mu
        exact ht ((mem_singleton.mp hU) ▸ hsub)
    rw [fil]
    by_cases ht : T ⊆ A ∩ B <;> simp [hits, ht]

lemma gram_split {F : Finset (Finset ℤ)} {Q : List (Finset ℤ)}
    (hc : TraceCertificate F Q) (x : Finset ℤ → ℤ) :
    sumZ F (fun A => sumZ F (fun B => x A * x B * f4Z (A ∩ B))) =
    sumZ F (fun A => x A * x A * (f4Z A - hits Q A)) + mass F x Q := by
  rw [mass_gram, ← sub_eq_iff_eq_add, ← sumZ_sub]
  refine sumZ_congr fun A ha => ?_
  rw [← sumZ_sub]
  conv_lhs => rw [← insert_erase ha]
  rw [sumZ_insert (notMem_erase A F)]
  have hzero : sumZ (F.erase A) (fun B =>
      x A * x B * f4Z (A ∩ B) - x A * x B * hits Q (A ∩ B)) = 0 := by
    apply sumZ_eq_zero
    intro B hb
    obtain ⟨hne, hbf⟩ := mem_erase.mp hb
    rw [hc.2.1 A ha B hbf hne.symm, sub_self]
  rw [hzero, add_zero, inter_self, mul_sub]

lemma small_support {F : Finset (Finset ℤ)} {Q : List (Finset ℤ)}
    (hc : TraceCertificate F Q) (x : Finset ℤ → ℤ)
    (diag : ∀ A ∈ F, x A ≠ 0 → f4Z A = hits Q A)
    (joint : ∀ T ∈ Q, coeffZ F x T = 0) :
    ∀ A ∈ F, x A ≠ 0 → A.card ≤ 5 := by
  intro U hu hux
  by_contra! h6
  let L := F.filter fun S => x S ≠ 0
  obtain ⟨A, ha, hmax⟩ := L.exists_max_image Finset.card ⟨U, mem_filter.mpr ⟨hu, hux⟩⟩
  have big : 6 ≤ A.card := le_trans h6 (hmax U (mem_filter.mpr ⟨hu, hux⟩))
  obtain ⟨haF, hax⟩ := mem_filter.mp ha
  obtain ⟨T, ht, sub, pivot⟩ := hc.2.2.2 A haF big (diag A haF hax)
  let I := F.filter (fun S => T ⊆ S)
  have haI : A ∈ I := mem_filter.mpr ⟨haF, sub⟩
  have h0 : sumZ I x = 0 := joint T ht
  have hrest : sumZ (I.erase A) x = 0 := by
    refine sumZ_eq_zero fun B hb => ?_
    obtain ⟨ne, hbI⟩ := mem_erase.mp hb
    obtain ⟨hbF, subB⟩ := mem_filter.mp hbI
    by_contra hx
    exact (pivot B hbF subB (diag B hbF hx) ne).not_ge
      (hmax B (mem_filter.mpr ⟨hbF, hx⟩))
  rw [← insert_erase haI, sumZ_insert (notMem_erase A I), hrest, add_zero] at h0
  exact hax h0

lemma support_of_certificate {F : Finset (Finset ℤ)} {Q : List (Finset ℤ)}
    (hleg : IsLegal F) (hge2 : ∀ A ∈ F, 2 ≤ A.card)
    (hc : TraceCertificate F Q) (x : Finset ℤ → ℤ)
    (hbil : sumZ F (fun A => sumZ F (fun B => x A * x B * f4Z (A ∩ B))) +
       sumZ (famUnion F) (fun v => coeffZ F x {v} * coeffZ F x {v}) +
       sumZ (ap3SubsetsZ (famUnion F)) (fun T => coeffZ F x T * coeffZ F x T) +
       sumZ (ap4SubsetsZ (famUnion F)) (fun T => coeffZ F x T * coeffZ F x T) = 0) :
    (∀ A ∈ F, x A ≠ 0 → IsAP A ∧ 2 ≤ A.card ∧ A.card ≤ 5) ∧
    (∀ T ∈ ap3SubsetsZ (famUnion F), coeffZ F x T * coeffZ F x T = 0) ∧
    (∀ T ∈ ap4SubsetsZ (famUnion F), coeffZ F x T * coeffZ F x T = 0) := by
  rw [gram_split hc] at hbil
  have dn : ∀ A ∈ F, 0 ≤ x A * x A * (f4Z A - hits Q A) :=
    fun A hA => Int.mul_nonneg (sq_int_nonneg _) (sub_nonneg.mpr (hc.2.2.1 A hA))
  have dg := sumZ_nonneg dn
  have ms := mass_properties F x Q
  have vn := sumZ_nonneg (S := famUnion F) (fun v _ => sq_int_nonneg (coeffZ F x {v}))
  have tn := sumZ_nonneg (S := ap3SubsetsZ (famUnion F)) (fun T _ => sq_int_nonneg (coeffZ F x T))
  have qn := sumZ_nonneg (S := ap4SubsetsZ (famUnion F)) (fun T _ => sq_int_nonneg (coeffZ F x T))
  have dg0 := sumZ_nonneg_eq_zero dn (by omega)
  have diag : ∀ A ∈ F, x A ≠ 0 → f4Z A = hits Q A := by
    intro A ha hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp (dg0 A ha)).resolve_left (mul_ne_zero hx hx))
  have small := small_support hc x diag (ms.2 (by omega))
  refine ⟨?_, sumZ_nonneg_eq_zero (fun T _ => sq_int_nonneg (coeffZ F x T)) (by omega),
    sumZ_nonneg_eq_zero (fun T _ => sq_int_nonneg (coeffZ F x T)) (by omega)⟩
  intro A ha hx
  have h5 := small A ha hx
  have zero := (diag A ha hx).trans (hits_empty_of_small hc.1 h5)
  exact ⟨((f4Z_eq_zero_iff_isAP_and_card_le_five (hleg.1 A ha)).mp zero).1, hge2 A ha, h5⟩

end
end Erdos272ShortInt
end

section
/-
Derived from Alp Albayrak, Erdos272_ShortIntersection_RankBound.lean,
version 5, 17 December 2026, doi:10.5281/zenodo.25345599
https://zenodo.org/records/25345599 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Ported to the Left to Solve imports, with changes to visibility, indexing,
kernel hypotheses and window argument by ogawa-tdu with Codex.
-/
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section
private lemma trace_kernel_act_repr {F : Finset (Finset ℤ)}
    (hleg : IsLegal F) (hge2 : ∀ A ∈ F, 2 ≤ A.card)
    {Q : List (Finset ℤ)} (hcert : TraceCertificate F Q)
    (hdef : 1 < deficiency F) :
    ∃ (x : Finset ℤ → ℤ) (Act : Finset (ℤ × ℕ)),
      (∀ A, A ∉ F → x A = 0) ∧
      Act.Nonempty ∧
      (∀ c : ℤ, ∀ d : ℕ, (c, d) ∈ Act ↔ (0 < d ∧ fullWindow c d ∈ F ∧ x (fullWindow c d) ≠ 0)) ∧
      (∀ A : Finset ℤ, x A = sumZ Act (fun p => x (fullWindow p.1 p.2) * winSyz p.1 p.2 A)) := by
  rcases exists_kernel_vec_of_deficiency_gt_one hdef with
    ⟨x, hx_out, ⟨A_nz, _, hxA_nz⟩, hx_sum0, hx_pairs0⟩
  have hbil := exact_f4Z_bilinear_identity F x
  have hRHS0 : sumZ F x * sumZ F x + sumZ (coveredPairs F) (fun e => coeffZ F x e * coeffZ F x e) = 0 := by
    rw [hx_sum0, Int.zero_mul, Int.zero_add]
    exact sumZ_eq_zero (fun e he => by rw [hx_pairs0 e he, Int.zero_mul])
  rw [hRHS0] at hbil
  obtain ⟨hx_supp_ap, hT0, hQ0⟩ :=
    support_of_certificate hleg hge2 hcert x hbil
  have hx_inc2 : ∀ T : Finset ℤ, T.card = 2 → sumZ F (fun A => if T ⊆ A then x A else 0) = 0 := by
    intro T hT2; rw [← sumZ_filter]
    by_cases hmem : T ∈ coveredPairs F
    · exact hx_pairs0 T hmem
    · have hemp : F.filter (fun A => T ⊆ A) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro A hA; rw [mem_filter] at hA
        exact hmem (mem_coveredPairs.mpr ⟨A, hA.1, hA.2, hT2⟩)
      rw [hemp, sumZ_empty]
  have hx_inc3 : ∀ T : Finset ℤ, IsAP3Z T → sumZ F (fun A => if T ⊆ A then x A else 0) = 0 := by
    intro T hT3; rw [← sumZ_filter]
    by_cases hsubV : T ⊆ famUnion F
    · rcases hT3 with ⟨a, d, hd, hTeq⟩
      have hTc3 : T.card = 3 := by rw [hTeq, card_insert_of_notMem (by simp; omega), card_pair (by omega)]
      exact sq_int_eq_zero (hT0 T (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubV, hTc3⟩, ⟨a, d, hd, hTeq⟩⟩))
    · have hemp : F.filter (fun A => T ⊆ A) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro A hA; rw [mem_filter] at hA
        exact hsubV (hA.2.trans (fun z hz => mem_biUnion.mpr ⟨A, hA.1, hz⟩))
      rw [hemp, sumZ_empty]
  have hx_inc4 : ∀ Q : Finset ℤ, IsAP4Z Q → sumZ F (fun A => if Q ⊆ A then x A else 0) = 0 := by
    intro Q hQ4; rw [← sumZ_filter]
    by_cases hsubV : Q ⊆ famUnion F
    · rcases hQ4 with ⟨a, d, hd, hQeq⟩
      have hQc4 : Q.card = 4 := by
        rw [hQeq, card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega), card_pair (by omega)]
      exact sq_int_eq_zero (hQ0 Q (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubV, hQc4⟩, ⟨a, d, hd, hQeq⟩⟩))
    · have hemp : F.filter (fun A => Q ⊆ A) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro A hA; rw [mem_filter] at hA
        exact hsubV (hA.2.trans (fun z hz => mem_biUnion.mpr ⟨A, hA.1, hz⟩))
      rw [hemp, sumZ_empty]
  let Act : Finset (ℤ × ℕ) :=
    ((famUnion F).biUnion (fun c => (activeWindowSteps F c).image (fun d => (c, d)))).filter
      (fun p => x (fullWindow p.1 p.2) ≠ 0)
  have hmem_Act : ∀ c : ℤ, ∀ d : ℕ,
      (c, d) ∈ Act ↔ (0 < d ∧ fullWindow c d ∈ F ∧ x (fullWindow c d) ≠ 0) := by
    intro c d; simp only [Act, mem_filter, mem_biUnion, mem_image, mem_activeWindowSteps]
    exact ⟨fun ⟨⟨_, _, _, ⟨hd, hWF⟩, heq⟩, hnz⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hd, hWF, hnz⟩,
           fun ⟨hd, hWF, hnz⟩ => ⟨⟨c, mem_biUnion.mpr ⟨fullWindow c d, hWF, by simp [fullWindow]⟩, d, ⟨hd, hWF⟩, rfl⟩, hnz⟩⟩
  let Ω : Finset (Finset ℤ) := F ∪ Act.biUnion (fun p => winSupp p.1 p.2)
  let wAct : ℤ × ℕ → ℤ := fun p => x (fullWindow p.1 p.2)
  let y : Finset ℤ → ℤ := fun A => x A - sumZ Act (fun p => wAct p * winSyz p.1 p.2 A)
  have hy_out : ∀ A, A ∉ Ω → y A = 0 := by
    intro A hnotΩ
    dsimp only [y]; rw [hx_out A (fun h => hnotΩ (mem_union_left _ h))]
    have hs0 : sumZ Act (fun p => wAct p * winSyz p.1 p.2 A) = 0 := by
      refine sumZ_eq_zero (fun p hp => ?_)
      have hnotW : A ∉ winSupp p.1 p.2 := fun h => hnotΩ (mem_union_right _ (mem_biUnion.mpr ⟨p, hp, h⟩))
      simp only [winSupp, mem_insert, mem_singleton, not_or] at hnotW
      rcases hnotW with ⟨n1, n2, n3, n4, n5, n6, n7⟩
      simp [winSyz, n1, n2, n3, n4, n5, n6, n7]
    rw [hs0]; omega
  have hy_Ω_struct : ∀ A ∈ Ω, y A ≠ 0 →
      (A.card = 5 ∧ ∃ c d, 0 < d ∧ A = fullWindow c d) ∨
      (A.card = 4 ∧ IsAP4Z A) ∨ (A.card = 3 ∧ IsAP3Z A) ∨ A.card = 2 := by
    intro A _ hyA
    by_cases hx0 : x A ≠ 0
    · have hAF : A ∈ F := by by_contra hnf; exact hx0 (hx_out A hnf)
      rcases hx_supp_ap A hAF hx0 with ⟨hap, h2, h5⟩
      have hcases : A.card = 5 ∨ A.card = 4 ∨ A.card = 3 ∨ A.card = 2 := by omega
      rcases hcases with hc5 | hc4 | hc3 | hc2
      · exact Or.inl ⟨hc5, eq_fullWindow_of_isAP_card_five hap hc5⟩
      · exact Or.inr (Or.inl ⟨hc4, isAP4Z_of_isAP_card_four hap hc4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hc3, isAP3Z_of_isAP_card_three hap hc3⟩))
      · exact Or.inr (Or.inr (Or.inr hc2))
    · have hx0' : x A = 0 := Classical.not_not.mp hx0
      have hsum_nz : sumZ Act (fun p => wAct p * winSyz p.1 p.2 A) ≠ 0 :=
        fun hs0 => hyA (by dsimp only [y]; rw [hx0', hs0]; omega)
      have hex_p : ∃ p ∈ Act, winSyz p.1 p.2 A ≠ 0 := by
        by_contra hno; apply hsum_nz
        refine sumZ_eq_zero (fun p hp => ?_)
        have hw0 : winSyz p.1 p.2 A = 0 := by by_contra hwnz; exact hno ⟨p, hp, hwnz⟩
        rw [hw0, Int.mul_zero]
      rcases hex_p with ⟨⟨c, d⟩, hpAct, hwnz⟩
      have hd : 0 < d := ((hmem_Act c d).mp hpAct).1
      rcases winSupp_cards_and_ap c hd with ⟨cL4, aL4, cR4, aR4, cM3, aM3, cW3, aW3, cL2, cR2⟩
      have h7 : A = fullWindow c d ∨ A = wL4 c d ∨ A = wR4 c d ∨
          A = wM3 c d ∨ A = wW3 c d ∨ A = wL2 c d ∨ A = wR2 c d := by
        by_contra hnone; simp only [not_or] at hnone
        rcases hnone with ⟨n1, n2, n3, n4, n5, n6, n7⟩
        exact hwnz (by simp [winSyz, n1, n2, n3, n4, n5, n6, n7])
      rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨fullWindow_card c hd, ⟨c, d, hd, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨cL4, aL4⟩)
      · exact Or.inr (Or.inl ⟨cR4, aR4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨cM3, aM3⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨cW3, aW3⟩))
      · exact Or.inr (Or.inr (Or.inr cL2))
      · exact Or.inr (Or.inr (Or.inr cR2))
  have hy_inc : ∀ T : Finset ℤ,
      sumZ Ω (fun A => if T ⊆ A then y A else 0) =
      sumZ F (fun A => if T ⊆ A then x A else 0) - sumZ Act (fun p => wAct p * winInc p.1 p.2 T) := by
    intro T
    have hsplit : ∀ A ∈ Ω, (if T ⊆ A then y A else 0) =
        (if T ⊆ A then x A else 0) - sumZ Act (fun p => wAct p * (if T ⊆ A then winSyz p.1 p.2 A else 0)) := by
      intro A _
      by_cases hTA : T ⊆ A
      · simp [hTA, y]
      · simp only [hTA, ↓reduceIte, Int.mul_zero, sumZ_zero]; omega
    rw [sumZ_congr hsplit, sumZ_sub]
    have hx_Ω : sumZ Ω (fun A => if T ⊆ A then x A else 0) = sumZ F (fun A => if T ⊆ A then x A else 0) := by
      symm; refine sumZ_subset subset_union_left (fun A _ hnotF => by simp [hx_out A hnotF])
    rw [hx_Ω, sumZ_comm]; congr 1
    refine sumZ_congr (fun p hp => ?_)
    rw [sumZ_mul_left, sum_winSyz_eq_winInc (fun W hW => mem_union_right _ (mem_biUnion.mpr ⟨p, hp, hW⟩)) T]
  have hy_no5 : ∀ A ∈ Ω, y A ≠ 0 → A.card ≠ 5 := by
    intro A hA hyA hc5
    rcases hy_Ω_struct A hA hyA with ⟨_, c0, d0, hd0, rfl⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | hc <;> try omega
    apply hyA; dsimp only [y]
    have hc0_5 : (fullWindow c0 d0).card = 5 := fullWindow_card c0 hd0
    by_cases hin : (c0, d0) ∈ Act
    · rw [act_sum_winSyz_eq_at wAct hin
          (by dsimp only; rw [winSyz_on_card5 hd0 hc0_5]; simp)
          (fun ⟨c, d⟩ hp hne => by
            dsimp only
            have hd : 0 < d := ((hmem_Act c d).mp hp).1
            rw [winSyz_on_card5 hd hc0_5]
            have hneW : fullWindow c0 d0 ≠ fullWindow c d := fun h =>
              hne (Prod.ext (fullWindow_inj hd0 hd h).1.symm (fullWindow_inj hd0 hd h).2.symm)
            simp [hneW])]
      dsimp only [wAct]; omega
    · have h0 : sumZ Act (fun p => wAct p * winSyz p.1 p.2 (fullWindow c0 d0)) = 0 := by
        refine sumZ_eq_zero (fun ⟨c, d⟩ hp => ?_)
        dsimp only
        have hd : 0 < d := ((hmem_Act c d).mp hp).1
        rw [winSyz_on_card5 hd hc0_5]
        have hneW : fullWindow c0 d0 ≠ fullWindow c d := fun h =>
          hin ((fullWindow_inj hd0 hd h).1 ▸ (fullWindow_inj hd0 hd h).2 ▸ hp)
        simp [hneW]
      have hx0 : x (fullWindow c0 d0) = 0 := by
        by_contra hnz
        have hWF : fullWindow c0 d0 ∈ F := by by_contra hnf; exact hnz (hx_out _ hnf)
        exact hin ((hmem_Act c0 d0).mpr ⟨hd0, hWF, hnz⟩)
      rw [h0, hx0]; omega
  have hy_cascade : ∀ k : ℕ,
      (∀ A ∈ Ω, y A ≠ 0 → A.card ≤ k) →
      (∀ A0 ∈ Ω, y A0 ≠ 0 → A0.card = k → sumZ Ω (fun A => if A0 ⊆ A then y A else 0) = 0) →
      ∀ A0 ∈ Ω, y A0 ≠ 0 → A0.card ≠ k := by
    intro k hle hsum0 A0 hA0 hyA0 hck
    have hinc0 := hsum0 A0 hA0 hyA0 hck
    rw [← insert_erase hA0, sumZ_insert (notMem_erase A0 Ω)] at hinc0
    simp only [Subset.rfl, ↓reduceIte] at hinc0
    have her0 : sumZ (Ω.erase A0) (fun A => if A0 ⊆ A then y A else 0) = 0 := by
      refine sumZ_eq_zero (fun A hAe => ?_)
      rcases mem_erase.mp hAe with ⟨hne, hAΩ⟩
      by_cases hsub : A0 ⊆ A
      · simp only [hsub, ↓reduceIte]; by_contra hynz
        have h1 := hle A hAΩ hynz
        have h2 : k ≤ A.card := hck ▸ card_le_card hsub
        exact hne (eq_of_subset_of_card_le hsub (by omega)).symm
      · simp [hsub]
    rw [her0, Int.add_zero] at hinc0
    exact hyA0 hinc0
  have hy_no4 : ∀ A ∈ Ω, y A ≠ 0 → A.card ≠ 4 := by
    refine hy_cascade 4 (fun A hA hyA => ?_) (fun A0 hA0 hyA0 hc4 => ?_)
    · have h5 := hy_no5 A hA hyA
      rcases hy_Ω_struct A hA hyA with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | hc <;> omega
    · have hQ4 : IsAP4Z A0 := by
        rcases hy_Ω_struct A0 hA0 hyA0 with ⟨hc, _⟩ | ⟨_, hq⟩ | ⟨hc, _⟩ | hc <;> [omega; exact hq; omega; omega]
      rw [hy_inc A0, hx_inc4 A0 hQ4]
      have hs0 : sumZ Act (fun p => wAct p * winInc p.1 p.2 A0) = 0 :=
        sumZ_eq_zero (fun p hp => by rw [winInc_eq_zero_of_isAP4Z ((hmem_Act p.1 p.2).mp hp).1 hQ4, Int.mul_zero])
      rw [hs0]; omega
  have hy_no3 : ∀ A ∈ Ω, y A ≠ 0 → A.card ≠ 3 := by
    refine hy_cascade 3 (fun A hA hyA => ?_) (fun A0 hA0 hyA0 hc3 => ?_)
    · have h5 := hy_no5 A hA hyA; have h4 := hy_no4 A hA hyA
      rcases hy_Ω_struct A hA hyA with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | hc <;> omega
    · have hT3 : IsAP3Z A0 := by
        rcases hy_Ω_struct A0 hA0 hyA0 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, ht⟩ | hc <;> [omega; omega; exact ht; omega]
      rw [hy_inc A0, hx_inc3 A0 hT3]
      have hs0 : sumZ Act (fun p => wAct p * winInc p.1 p.2 A0) = 0 :=
        sumZ_eq_zero (fun p hp => by rw [winInc_eq_zero_of_isAP3Z ((hmem_Act p.1 p.2).mp hp).1 hT3, Int.mul_zero])
      rw [hs0]; omega
  have hy_no2 : ∀ A ∈ Ω, y A ≠ 0 → A.card ≠ 2 := by
    refine hy_cascade 2 (fun A hA hyA => ?_) (fun A0 hA0 hyA0 hc2 => ?_)
    · have h5 := hy_no5 A hA hyA; have h4 := hy_no4 A hA hyA; have h3 := hy_no3 A hA hyA
      rcases hy_Ω_struct A hA hyA with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | hc <;> omega
    · rw [hy_inc A0, hx_inc2 A0 hc2]
      have hs0 : sumZ Act (fun p => wAct p * winInc p.1 p.2 A0) = 0 :=
        sumZ_eq_zero (fun p hp => by rw [winInc_eq_zero_of_pair ((hmem_Act p.1 p.2).mp hp).1 hc2, Int.mul_zero])
      rw [hs0]; omega
  have hx_repr : ∀ A : Finset ℤ, x A = sumZ Act (fun p => x (fullWindow p.1 p.2) * winSyz p.1 p.2 A) := by
    intro A
    have hy0 : y A = 0 := by
      by_cases hA : A ∈ Ω
      · by_contra hnz
        have h5 := hy_no5 A hA hnz; have h4 := hy_no4 A hA hnz
        have h3 := hy_no3 A hA hnz; have h2 := hy_no2 A hA hnz
        rcases hy_Ω_struct A hA hnz with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | hc <;> omega
      · exact hy_out A hA
    dsimp only [y, wAct] at hy0; omega
  have hAct_ne : Act.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have h0 := hx_repr A_nz; rw [hemp, sumZ_empty] at h0; exact hxA_nz h0
  exact ⟨x, Act, hx_out, hAct_ne, hmem_Act, hx_repr⟩

lemma trace_deficiency_gt_one_forces_window_core {F : Finset (Finset ℤ)}
    (hleg : IsLegal F) (hge2 : ∀ A ∈ F, 2 ≤ A.card)
    {Q : List (Finset ℤ)} (hcert : TraceCertificate F Q)
    (hdef : 1 < deficiency F) :
    ∃ (c0 : ℤ) (d0 : ℕ), 0 < d0 ∧
      wL2 c0 d0 ∈ F ∧ wR2 c0 d0 ∈ F ∧ wM3 c0 d0 ∈ F ∧ fullWindow c0 d0 ∈ F := by
  rcases trace_kernel_act_repr hleg hge2 hcert hdef with
    ⟨x, Act, hx_out, hAct_ne, hmem_Act, hx_repr⟩
  let wAct : ℤ × ℕ → ℤ := fun p => x (fullWindow p.1 p.2)
  let C_act := Act.image Prod.fst
  have hC_ne : C_act.Nonempty := hAct_ne.image _
  let c_min := C_act.min' hC_ne
  let c_max := C_act.max' hC_ne
  rcases mem_image.mp (C_act.min'_mem hC_ne) with ⟨p_min, hp_min, hc_min_eq⟩
  rcases mem_image.mp (C_act.max'_mem hC_ne) with ⟨p_max, hp_max, hc_max_eq⟩
  set d1 := p_min.2
  set d2 := p_max.2
  have hp1_Act : (c_min, d1) ∈ Act := by
    have heq : (c_min, d1) = p_min := Prod.ext hc_min_eq.symm rfl
    rw [heq]; exact hp_min
  have hp2_Act : (c_max, d2) ∈ Act := by
    have heq : (c_max, d2) = p_max := Prod.ext hc_max_eq.symm rfl
    rw [heq]; exact hp_max
  have hd1 : 0 < d1 := ((hmem_Act c_min d1).mp hp1_Act).1
  have hd2 : 0 < d2 := ((hmem_Act c_max d2).mp hp2_Act).1
  have hmem_F_of_act_eq : ∀ W : Finset ℤ, ∀ p0 : ℤ × ℕ, p0 ∈ Act →
      winSyz p0.1 p0.2 W = 1 → (∀ p ∈ Act, p ≠ p0 → winSyz p.1 p.2 W = 0) → W ∈ F := by
    intro W p0 hp0 h1 h0
    by_contra hnf
    have hx0 := hx_out W hnf
    rw [hx_repr W, act_sum_winSyz_eq_at wAct hp0 h1 h0] at hx0
    exact ((hmem_Act p0.1 p0.2).mp hp0).2.2 hx0
  have hwL2_min_F : wL2 c_min d1 ∈ F := by
    refine hmem_F_of_act_eq (wL2 c_min d1) (c_min, d1) hp1_Act ?_ ?_
    · dsimp only
      rw [winSyz_on_card2 hd1 (wL2_card c_min hd1)]
      have hneR : wL2 c_min d1 ≠ wR2 c_min d1 := fun h => by
        have hmem : c_min + 2 * (d1 : ℤ) ∈ wL2 c_min d1 := by rw [h]; simp [wR2]
        simp only [wL2, mem_insert, mem_singleton] at hmem; omega
      simp [hneR]
    · rintro ⟨c, d⟩ hp hne
      dsimp only
      have hd : 0 < d := ((hmem_Act c d).mp hp).1
      have hc_ge : c_min ≤ c := C_act.min'_le c (mem_image.mpr ⟨(c, d), hp, rfl⟩)
      rw [winSyz_on_card2 hd (wL2_card c_min hd1)]
      have nL : wL2 c_min d1 ≠ wL2 c d := fun h => by
        have h1 : c - 2 * (d : ℤ) ∈ wL2 c_min d1 := by rw [h]; simp [wL2]
        have h2 : c ∈ wL2 c_min d1 := by rw [h]; simp [wL2]
        simp only [wL2, mem_insert, mem_singleton] at h1 h2
        exact hne (Prod.ext (by omega) (by omega))
      have nR : wL2 c_min d1 ≠ wR2 c d := fun h => by
        have h1 : c ∈ wL2 c_min d1 := by rw [h]; simp [wR2]
        have h2 : c + 2 * (d : ℤ) ∈ wL2 c_min d1 := by rw [h]; simp [wR2]
        simp only [wL2, mem_insert, mem_singleton] at h1 h2; omega
      simp [nL, nR]
  have hwR2_max_F : wR2 c_max d2 ∈ F := by
    refine hmem_F_of_act_eq (wR2 c_max d2) (c_max, d2) hp2_Act ?_ ?_
    · dsimp only
      rw [winSyz_on_card2 hd2 (wR2_card c_max hd2)]
      have hneL : wR2 c_max d2 ≠ wL2 c_max d2 := fun h => by
        have hmem : c_max - 2 * (d2 : ℤ) ∈ wR2 c_max d2 := by rw [h]; simp [wL2]
        simp only [wR2, mem_insert, mem_singleton] at hmem; omega
      simp [hneL]
    · rintro ⟨c, d⟩ hp hne
      dsimp only
      have hd : 0 < d := ((hmem_Act c d).mp hp).1
      have hc_le : c ≤ c_max := C_act.le_max' c (mem_image.mpr ⟨(c, d), hp, rfl⟩)
      rw [winSyz_on_card2 hd (wR2_card c_max hd2)]
      have nL : wR2 c_max d2 ≠ wL2 c d := fun h => by
        have h1 : c - 2 * (d : ℤ) ∈ wR2 c_max d2 := by rw [h]; simp [wL2]
        have h2 : c ∈ wR2 c_max d2 := by rw [h]; simp [wL2]
        simp only [wR2, mem_insert, mem_singleton] at h1 h2; omega
      have nR : wR2 c_max d2 ≠ wR2 c d := fun h => by
        have h1 : c ∈ wR2 c_max d2 := by rw [h]; simp [wR2]
        have h2 : c + 2 * (d : ℤ) ∈ wR2 c_max d2 := by rw [h]; simp [wR2]
        simp only [wR2, mem_insert, mem_singleton] at h1 h2
        exact hne (Prod.ext (by omega) (by omega))
      simp [nL, nR]
  have hc_eq : c_min = c_max := by
    have hle : c_min ≤ c_max := C_act.min'_le c_max (C_act.max'_mem hC_ne)
    by_contra hne_c
    have hne_sets : wL2 c_min d1 ≠ wR2 c_max d2 := fun h => by
      have hmem : c_min ∈ wR2 c_max d2 := by rw [← h]; simp [wL2]
      simp only [wR2, mem_insert, mem_singleton] at hmem; omega
    rcases (hleg.2 _ hwL2_min_F _ hwR2_max_F hne_sets).1 with ⟨z, hz⟩
    simp only [wL2, wR2, mem_inter, mem_insert, mem_singleton] at hz
    rcases hz.1 with rfl | rfl <;> rcases hz.2 with h2 | h2 <;> omega
  set c0 := c_min
  have hAct_c0 : ∀ p ∈ Act, p.1 = c0 := by
    intro p hp
    have h1 : c0 ≤ p.1 := C_act.min'_le p.1 (mem_image.mpr ⟨p, hp, rfl⟩)
    have h2 : p.1 ≤ c_max := C_act.le_max' p.1 (mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  let D_act := Act.image Prod.snd
  have hD_ne : D_act.Nonempty := hAct_ne.image _
  let d0 := D_act.min' hD_ne
  rcases mem_image.mp (D_act.min'_mem hD_ne) with ⟨p0, hp0, hd0_eq⟩
  have hp0_Act : (c0, d0) ∈ Act := by
    have hp0_c : p0.1 = c0 := hAct_c0 p0 hp0
    have heq : (c0, d0) = p0 := Prod.ext hp0_c.symm hd0_eq.symm
    rw [heq]; exact hp0
  rcases (hmem_Act c0 d0).mp hp0_Act with ⟨hd0_pos, hW0_F, _⟩
  have hwL2_0_F : wL2 c0 d0 ∈ F := by
    refine hmem_F_of_act_eq (wL2 c0 d0) (c0, d0) hp0_Act ?_ ?_
    · dsimp only
      rw [winSyz_on_card2 hd0_pos (wL2_card c0 hd0_pos)]
      have hneR : wL2 c0 d0 ≠ wR2 c0 d0 := fun h => by
        have hmem : c0 + 2 * (d0 : ℤ) ∈ wL2 c0 d0 := by rw [h]; simp [wR2]
        simp only [wL2, mem_insert, mem_singleton] at hmem; omega
      simp [hneR]
    · rintro ⟨c, d⟩ hp hne
      dsimp only
      have hc : c = c0 := hAct_c0 (c, d) hp
      have hd : 0 < d := ((hmem_Act c d).mp hp).1
      rw [winSyz_on_card2 hd (wL2_card c0 hd0_pos)]
      have nL : wL2 c0 d0 ≠ wL2 c d := fun h => by
        have hmem : c - 2 * (d : ℤ) ∈ wL2 c0 d0 := by rw [h]; simp [wL2]
        simp only [wL2, mem_insert, mem_singleton] at hmem; exact hne (Prod.ext hc (by omega))
      have nR : wL2 c0 d0 ≠ wR2 c d := fun h => by
        have hmem : c + 2 * (d : ℤ) ∈ wL2 c0 d0 := by rw [h]; simp [wR2]
        simp only [wL2, mem_insert, mem_singleton] at hmem; omega
      simp [nL, nR]
  have hwR2_0_F : wR2 c0 d0 ∈ F := by
    refine hmem_F_of_act_eq (wR2 c0 d0) (c0, d0) hp0_Act ?_ ?_
    · dsimp only
      rw [winSyz_on_card2 hd0_pos (wR2_card c0 hd0_pos)]
      have hneL : wR2 c0 d0 ≠ wL2 c0 d0 := fun h => by
        have hmem : c0 - 2 * (d0 : ℤ) ∈ wR2 c0 d0 := by rw [h]; simp [wL2]
        simp only [wR2, mem_insert, mem_singleton] at hmem; omega
      simp [hneL]
    · rintro ⟨c, d⟩ hp hne
      dsimp only
      have hc : c = c0 := hAct_c0 (c, d) hp
      have hd : 0 < d := ((hmem_Act c d).mp hp).1
      rw [winSyz_on_card2 hd (wR2_card c0 hd0_pos)]
      have nL : wR2 c0 d0 ≠ wL2 c d := fun h => by
        have hmem : c - 2 * (d : ℤ) ∈ wR2 c0 d0 := by rw [h]; simp [wL2]
        simp only [wR2, mem_insert, mem_singleton] at hmem; omega
      have nR : wR2 c0 d0 ≠ wR2 c d := fun h => by
        have hmem : c + 2 * (d : ℤ) ∈ wR2 c0 d0 := by rw [h]; simp [wR2]
        simp only [wR2, mem_insert, mem_singleton] at hmem; exact hne (Prod.ext hc (by omega))
      simp [nL, nR]
  have hwM3_0_F : wM3 c0 d0 ∈ F := by
    have hc3_0 : (wM3 c0 d0).card = 3 := (winSupp_cards_and_ap c0 hd0_pos).2.2.2.2.1
    refine hmem_F_of_act_eq (wM3 c0 d0) (c0, d0) hp0_Act ?_ ?_
    · dsimp only
      rw [winSyz_on_card3 hd0_pos hc3_0]
      have nW3 : wM3 c0 d0 ≠ wW3 c0 d0 := fun h => by
        have hmem : c0 + 2 * (d0 : ℤ) ∈ wM3 c0 d0 := by rw [h]; simp [wW3]
        simp only [wM3, mem_insert, mem_singleton] at hmem; omega
      simp [nW3]
    · rintro ⟨c, d⟩ hp hne
      dsimp only
      have hd_ge : d0 ≤ d := D_act.min'_le d (mem_image.mpr ⟨(c, d), hp, rfl⟩)
      have hc : c = c0 := hAct_c0 (c, d) hp
      have hd : 0 < d := ((hmem_Act c d).mp hp).1
      rw [winSyz_on_card3 hd hc3_0]
      have nM3 : wM3 c0 d0 ≠ wM3 c d := fun h => by
        have hmem : c + (d : ℤ) ∈ wM3 c0 d0 := by rw [h]; simp [wM3]
        simp only [wM3, mem_insert, mem_singleton] at hmem; exact hne (Prod.ext hc (by omega))
      have nW3 : wM3 c0 d0 ≠ wW3 c d := fun h => by
        have hmem : c + 2 * (d : ℤ) ∈ wM3 c0 d0 := by rw [h]; simp [wW3]
        simp only [wM3, mem_insert, mem_singleton] at hmem; omega
      simp [nM3, nW3]
  exact ⟨c0, d0, hd0_pos, hwL2_0_F, hwR2_0_F, hwM3_0_F, hW0_F⟩

/-- The witness that breaks the center can lie outside the tested subfamily. -/
theorem ambient_deficiency {F G : Finset (Finset ℤ)} {Q : List (Finset ℤ)}
    (hleg : IsLegal F) (hsf : IsStarFree F) (hGF : G ⊆ F)
    (hcert : TraceCertificate G Q) : deficiency G ≤ 1 := by
  by_contra hgt1
  have hdef : 1 < deficiency G := by omega
  have subleg : IsLegal G := ⟨fun A ha => hleg.1 A (hGF ha),
    fun A ha B hb => hleg.2 A (hGF ha) B (hGF hb)⟩
  have hge2 : ∀ A ∈ G, 2 ≤ A.card :=
    fun A ha => card_ge_two_of_isLegal_isStarFree hleg hsf A (hGF ha)
  have hno_center : ∀ c : ℤ, ∃ B ∈ F, c ∉ B := by
    rcases hsf with rfl | hnc
    · have emp := subset_empty.mp hGF
      unfold deficiency coveredPairs at hdef
      simp [emp] at hdef
    · exact hnc
  rcases trace_deficiency_gt_one_forces_window_core subleg hge2 hcert hdef with
    ⟨c0, d0, hd0_pos, hL, hR, hM, hW⟩
  have hwL2_0_F := hGF hL
  have hwR2_0_F := hGF hR
  have hwM3_0_F := hGF hM
  have hW0_F := hGF hW
  rcases hno_center c0 with ⟨B0, hB0_F, hc0_B0⟩
  have hne_L : wL2 c0 d0 ≠ B0 := fun h => hc0_B0 (by rw [← h]; simp [wL2])
  have hne_R : wR2 c0 d0 ≠ B0 := fun h => hc0_B0 (by rw [← h]; simp [wR2])
  have hne_M : wM3 c0 d0 ≠ B0 := fun h => hc0_B0 (by rw [← h]; simp [wM3])
  have hne_W : fullWindow c0 d0 ≠ B0 := fun h => hc0_B0 (by rw [← h]; simp [fullWindow])
  rcases (hleg.2 _ hwL2_0_F _ hB0_F hne_L).1 with ⟨zL, hzL⟩
  rcases (hleg.2 _ hwR2_0_F _ hB0_F hne_R).1 with ⟨zR, hzR⟩
  rcases (hleg.2 _ hwM3_0_F _ hB0_F hne_M).1 with ⟨zM, hzM⟩
  simp only [wL2, wR2, wM3, mem_inter, mem_insert, mem_singleton] at hzL hzR hzM
  have hL_in : c0 - 2 * (d0 : ℤ) ∈ B0 := by
    rcases hzL.1 with rfl | rfl <;> [exact hzL.2; exact False.elim (hc0_B0 hzL.2)]
  have hR_in : c0 + 2 * (d0 : ℤ) ∈ B0 := by
    rcases hzR.1 with rfl | rfl <;> [exact False.elim (hc0_B0 hzR.2); exact hzR.2]
  have hM_cases : zM = c0 - (d0 : ℤ) ∨ zM = c0 + (d0 : ℤ) := by
    rcases hzM.1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hc0_B0 hzM.2)
    · exact Or.inr rfl
  let P := fullWindow c0 d0 ∩ B0
  have hP_ap : IsAP P := hleg.2 _ hW0_F _ hB0_F hne_W
  have hP_sub : P ⊆ puncturedWindow c0 d0 := by
    intro z hz; rw [mem_inter, fullWindow, mem_insert] at hz
    rcases hz.1 with rfl | hzp <;> [exact False.elim (hc0_B0 hz.2); exact hzp]
  have hP_le2 : P.card ≤ 2 := ap_subset_puncturedWindow_card_le_two hd0_pos hP_sub hP_ap
  have h3_sub : ({c0 - 2 * (d0 : ℤ), zM, c0 + 2 * (d0 : ℤ)} : Finset ℤ) ⊆ P := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_inter.mpr ⟨by simp [fullWindow, puncturedWindow], hL_in⟩
    · refine mem_inter.mpr ⟨?_, hzM.2⟩; rcases hM_cases with rfl | rfl <;> simp [fullWindow, puncturedWindow]
    · exact mem_inter.mpr ⟨by simp [fullWindow, puncturedWindow], hR_in⟩
  have h3_card : ({c0 - 2 * (d0 : ℤ), zM, c0 + 2 * (d0 : ℤ)} : Finset ℤ).card = 3 := by
    have h1 : c0 - 2 * (d0 : ℤ) ≠ zM := by rcases hM_cases with rfl | rfl <;> omega
    have h2 : c0 - 2 * (d0 : ℤ) ≠ c0 + 2 * (d0 : ℤ) := by omega
    have h3 : zM ≠ c0 + 2 * (d0 : ℤ) := by rcases hM_cases with rfl | rfl <;> omega
    rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
  have hP_ge3 : 3 ≤ P.card := h3_card ▸ card_le_card h3_sub
  omega

end
end Erdos272ShortInt
end

section
/-!
Transport of the signed incidence bound to the original natural-number problem.
All upper bounds refer to a subfamily of a non-starred ambient family.
-/

open Finset Erdos272ShortInt OMA.S_arxiv_2607_23004
open scoped Classical

namespace E272H3

abbrev Row := Finset ℕ
abbrev Family := Finset Row

def liftRow (A : Row) : Finset ℤ := A.image (fun i : ℕ => (i : ℤ))
def liftFam (A : Family) := A.image liftRow
def pairs (A : Family) := A.biUnion fun S => S.powersetCard 2

lemma mem_lift {i : ℕ} {A : Row} : (i : ℤ) ∈ liftRow A ↔ i ∈ A := by
  simp [liftRow]

lemma liftInj : Function.Injective liftRow := by
  intro A B h
  ext i
  rw [← mem_lift, h, mem_lift]

lemma liftCard (A : Row) : (liftRow A).card = A.card :=
  card_image_of_injective A (show Function.Injective (fun i : ℕ => (i : ℤ)) from
    fun _ _ h => Int.ofNat_injective h)

lemma liftFamCard (A : Family) : (liftFam A).card = A.card :=
  card_image_of_injective _ liftInj

lemma liftInter (A B : Row) : liftRow A ∩ liftRow B = liftRow (A ∩ B) := by
  ext z
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_lift.mpr (mem_inter.mpr ⟨hi,mem_lift.mp hb⟩)
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem_inter.mpr ⟨mem_lift.mpr (mem_inter.mp hi).1, mem_lift.mpr (mem_inter.mp hi).2⟩

lemma liftAP {A : Row} (ha : OMA.S_arxiv_2607_23004.IsAP A) :
    Erdos272ShortInt.IsAP (liftRow A) := by
  obtain ⟨a,d,k,hk,hd,rfl⟩ := ha
  have inj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)
  have size : (liftRow ((range k).image (fun i => a + i * d))).card = k := by
    rw [liftCard, card_image_of_injective _ inj, card_range]
  refine ⟨card_pos.mp (by omega), (a : ℤ), d, hd, ?_⟩
  rw [size, liftRow, image_image]
  simp [Function.comp_def]

lemma liftNoCenter {A : Family} (h : ¬ ∃ i : ℕ, ∀ S ∈ A, i ∈ S) :
    IsStarFree (liftFam A) := by
  right
  intro z
  by_contra! hz
  have hs : ∀ S ∈ A, z ∈ liftRow S := fun S hS => hz _ (mem_image_of_mem liftRow hS)
  have hex : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at h
    simp at h
  obtain ⟨S, hS⟩ := hex
  obtain ⟨i, _, rfl⟩ := mem_image.mp (hs S hS)
  exact h ⟨i, fun T hT => mem_lift.mp (hs T hT)⟩

lemma liftLegal {N : ℕ} {A : Family} (h : IsArithInterFamily N A)
    (hn : 1 < A.card) : IsLegal (liftFam A) := by
  have ap : ∀ S ∈ A, ∀ T ∈ A, S ≠ T →
      Erdos272ShortInt.IsAP (liftRow S ∩ liftRow T) := by
    intro S hS T hT hne
    rw [liftInter]
    exact liftAP (h.2 S hS T hT hne)
  constructor
  · intro S hS
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
    obtain ⟨a, ha, b, hb, hnab⟩ := one_lt_card.mp hn
    by_cases e : s = a
    · subst s
      exact (ap a ha b hb hnab).1.mono inter_subset_left
    · exact (ap s hs a ha e).1.mono inter_subset_left
  · intro S hS T hT ne
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hT
    exact ap s hs t ht (fun eq => ne (congrArg liftRow eq))

lemma liftPairs (A : Family) : coveredPairs (liftFam A) ⊆ liftFam (pairs A) := by
  intro p hp
  obtain ⟨S, hS, hsub, hc⟩ := mem_coveredPairs.mp hp
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
  let T := s.filter fun i : ℕ => (i : ℤ) ∈ p
  have hT : liftRow T = p := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsub hz)
      exact mem_lift.mpr (mem_filter.mpr ⟨hi,hz⟩)
  have count := liftCard T
  rw [hT, hc] at count
  exact mem_image.mpr ⟨T, mem_biUnion.mpr ⟨s, hs,
    mem_powersetCard.mpr ⟨filter_subset _ s, count.symm⟩⟩, hT⟩

lemma pairs_bound {N : ℕ} {A B : Family} (h : IsArithInterFamily N A) (hB : B ⊆ A) :
    (pairs B).card ≤ N.choose 2 := by
  have sub : pairs B ⊆ (Icc 1 N).powersetCard 2 := by
    intro p hp
    obtain ⟨s,hs,ht⟩ := mem_biUnion.mp hp
    obtain ⟨sub,cs⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sub.trans (mem_powerset.mp (h.1 (hB hs))),cs⟩
  simpa [card_powersetCard, Nat.card_Icc] using card_le_card sub

/-- An arbitrary subfamily B is allowed to have a common center. -/
theorem certified_subfamily {N : ℕ} {A B : Family} (h : IsArithInterFamily N A)
    (nonstar : ¬ ∃ i : ℕ, ∀ S ∈ A, i ∈ S) (sub : B ⊆ A)
    {Q : List (Finset ℤ)} (cert : TraceCertificate (liftFam B) Q) :
    B.card ≤ (pairs B).card + 1 := by
  by_cases size : 1 < A.card
  · have z := ambient_deficiency (liftLegal h size) (liftNoCenter nonstar)
      (show liftFam B ⊆ liftFam A from image_mono liftRow sub) cert
    have u := card_le_card (liftPairs B)
    unfold deficiency at z
    rw [liftFamCard] at z u
    omega
  · have := card_le_card sub
    omega

end E272H3
end

section
/-! Balanced blocks for four-term progressions. -/
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section

def quadMax (n : ℕ) : ℕ := (n-1)*(n-2)/6

lemma rank_mono {S : Finset ℤ} {x y : ℤ} (h : x ≤ y) : ltCount S x ≤ ltCount S y :=
  card_le_card (show S.filter (· < x) ⊆ S.filter (· < y) by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,lt_of_lt_of_le (mem_filter.mp hv).2 h⟩)

def inside (S : Finset ℤ) (l u : ℕ) :=
  S.filter (fun x => l ≤ ltCount S x ∧ ltCount S x < u)

lemma inside_card (S : Finset ℤ) {l u : ℕ} (hu : u ≤ S.card) :
    (inside S l u).card = u - l := by
  have eq : (inside S l u).image (ltCount S) = Ico l u := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_Ico.mpr (mem_filter.mp hx).2
    · intro hi
      obtain ⟨a,b⟩ := mem_Ico.mp hi
      have hm : i ∈ S.image (ltCount S) := by
        rw [ltCount_image_eq_range]
        exact mem_range.mpr (lt_of_lt_of_le b hu)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,a,b⟩,rfl⟩
  rw [← card_image_of_injOn ((ltCount_injOn S).mono
    (show ↑(inside S l u) ⊆ (↑S : Set ℤ) from fun _ h => (mem_filter.mp h).1)),eq,Nat.card_Ico]

def recover (i : ℤ) (p : Finset ℤ) : Finset ℤ :=
  if h : p.Nonempty then
    let x := p.min' h
    let d := p.max' h - x
    let a := x - i*d
    {a,a+d,a+2*d,a+3*d}
  else ∅

lemma recover_pair (i x y : ℤ) (lt : x < y) :
    recover i {x,y} = {x-i*(y-x),x-i*(y-x)+(y-x),x-i*(y-x)+2*(y-x),x-i*(y-x)+3*(y-x)} := by
  have ne : ({x,y} : Finset ℤ).Nonempty := ⟨x,by simp⟩
  have lo : ({x,y} : Finset ℤ).min' ne = x := by
    apply le_antisymm (min'_le _ x (by simp))
    apply le_min'
    intro z hz
    simp at hz
    omega
  have hi : ({x,y} : Finset ℤ).max' ne = y := by
    apply le_antisymm _ (le_max' _ y (by simp))
    apply max'_le
    intro z hz
    simp at hz
    omega
  simp only [recover,dif_pos ne,lo,hi]

lemma pack_three {n : ℕ} :
    (n/3).choose 2 + ((2*n/3)-(n/3)).choose 2 + (n-(2*n/3)).choose 2 = quadMax n := by
  unfold quadMax
  by_cases sm : n < 3
  · interval_cases n <;> decide
  have h₀ := two_mul_choose_two (n/3)
  set q := n / 3
  have u := Nat.sub_add_cancel (show 1 ≤ q by omega)
  have h := two_mul_choose_two (q+1)
  rw [Nat.add_sub_cancel] at h
  have r : n = 3*q ∨ n = 3*q+1 ∨ n = 3*q+2 := by omega
  rcases r with r | r | r
  · rw [show 2*n/3-q = q by omega,show n-2*n/3 = q by omega]
    have e : (n-1)*(n-2) = 9*(q*(q-1))+2 := by
      rw [show n-1=3*(q-1)+2 by omega,show n-2=3*(q-1)+1 by omega]
      nlinarith
    omega
  · rw [show 2*n/3-q = q by omega,show n-2*n/3 = q+1 by omega]
    have e : (n-1)*(n-2) = 6*(q*(q-1))+3*((q+1)*q) := by
      rw [show n-1=3*q by omega,show n-2=3*(q-1)+2 by omega]
      nlinarith
    omega
  · rw [show 2*n/3-q = q+1 by omega,show n-2*n/3 = q+1 by omega]
    have e : (n-1)*(n-2) = 3*(q*(q-1))+6*((q+1)*q) := by
      rw [show n-1=3*q+1 by omega,show n-2=3*q by omega]
      nlinarith
    omega

lemma quad_bound (S : Finset ℤ) : (ap4SubsetsZ S).card ≤ quadMax S.card := by
  let m := S.card
  let a := m/3
  let b := 2*m/3
  let group (l u : ℕ) (i : ℤ) := ((inside S l u).powersetCard 2).image (recover i)
  have mem {l u : ℕ} {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) (lt : x < y)
      (lo : l ≤ ltCount S x) (hi : ltCount S y < u) (i : ℤ) :
      recover i {x,y} ∈ group l u i := by
    have e := rank_mono (S := S) lt.le
    apply mem_image_of_mem
    apply mem_powersetCard.mpr
    exact ⟨insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hx,lo,by omega⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,by omega,hi⟩)⟩,card_pair lt.ne⟩
  have sub : ap4SubsetsZ S ⊆ group 0 a 0 ∪ group a b 1 ∪ group b m 2 := by
    intro T ht
    obtain ⟨hc,t,d,hd,rfl⟩ := mem_filter.mp ht
    have g := (mem_powersetCard.mp hc).1
    have h0 := g (by simp : t ∈ ({t,t+d,t+2*(d:ℤ),t+3*(d:ℤ)} : Finset ℤ))
    have h1 := g (by simp : t+(d:ℤ) ∈ ({t,t+d,t+2*(d:ℤ),t+3*(d:ℤ)} : Finset ℤ))
    have h2 := g (by simp : t+2*(d:ℤ) ∈ ({t,t+d,t+2*(d:ℤ),t+3*(d:ℤ)} : Finset ℤ))
    have h3 := g (by simp : t+3*(d:ℤ) ∈ ({t,t+d,t+2*(d:ℤ),t+3*(d:ℤ)} : Finset ℤ))
    by_cases u : ltCount S (t+d) < a
    · have k := mem h0 h1 (by omega) (Nat.zero_le _) u 0
      rw [recover_pair _ _ _ (by omega)] at k
      apply mem_union_left
      apply mem_union_left
      convert k using 1 <;> ring_nf
    by_cases v : ltCount S (t+2*(d:ℤ)) < b
    · have k := mem h1 h2 (by omega) (le_of_not_gt u) v 1
      rw [recover_pair _ _ _ (by omega)] at k
      apply mem_union_left
      apply mem_union_right
      convert k using 1 <;> ring_nf
    have k := mem h2 h3 (by omega) (le_of_not_gt v) (ltCount_lt_card h3) 2
    rw [recover_pair _ _ _ (by omega)] at k
    apply mem_union_right
    convert k using 1 <;> ring_nf
  have bd (l u : ℕ) (hu : u ≤ S.card) (i : ℤ) : (group l u i).card ≤ (u-l).choose 2 := by
    apply card_image_le.trans
    rw [card_powersetCard,inside_card S hu]
  rw [← pack_three]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (bd 0 a (by unfold a m; omega) 0)
      (bd a b (by unfold b m; omega) 1))) (bd b m le_rfl 2)))

end
end Erdos272ShortInt
end

section
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section

lemma g_succ (n : ℕ) : gBound (n+1) = gBound n + n/2 := by
  induction n with
  | zero => rw [gBound_one,gBound_zero]
  | succ n ih => rw [gBound_step_two]; omega

lemma quad_succ (n : ℕ) : quadMax (n+1) = quadMax n + n/3 := by
  rw [← pack_three,← pack_three]
  let q := n/3
  have h : n = 3*q ∨ n = 3*q+1 ∨ n = 3*q+2 := by omega
  have ht : (q+1).choose 2 = q.choose 2 + q := by simp [Nat.choose_succ_succ]; omega
  rcases h with e | e | e
  · rw [show (n+1)/3 = q by omega,show 2*(n+1)/3-q=q by omega,
      show n+1-2*(n+1)/3=q+1 by omega,show 2*n/3-n/3=q by omega,show n-2*n/3=q by omega]
    simp only [ht,q]; omega
  · rw [show (n+1)/3 = q by omega,show 2*(n+1)/3-q=q+1 by omega,
      show n+1-2*(n+1)/3=q+1 by omega,show 2*n/3-n/3=q by omega,show n-2*n/3=q+1 by omega]
    simp only [ht,q]; omega
  · rw [show (n+1)/3 = q+1 by omega,show 2*(n+1)/3-(q+1)=q+1 by omega,
      show n+1-2*(n+1)/3=q+1 by omega,show 2*n/3-n/3=q+1 by omega,show n-2*n/3=q+1 by omega]
    simp only [ht,q]; omega

lemma ap_lower_step {a : ℤ} {d : ℕ} (hd : 0 < d) (n : ℕ)
    {k : ℕ} {P : Finset ℤ → Prop} [DecidablePred P] {m : ℕ} (t : ℕ → Finset ℤ)
    (ht : ∀ i < m, a ∈ t i ∧ t i ∈ ((apRangeZ a d (n+1)).powersetCard k).filter P)
    (inj : Function.Injective t) :
    (((apRangeZ (a+d) d n).powersetCard k).filter P).card + m ≤
    (((apRangeZ a d (n+1)).powersetCard k).filter P).card := by
  have sub : apRangeZ (a+d) d n ⊆ apRangeZ a d (n+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)),by push_cast; ring⟩
  have no : a ∉ apRangeZ (a+d) d n := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have := mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg d)
    omega
  let J := ((apRangeZ (a+d) d n).powersetCard k).filter P
  have dj : Disjoint J ((range m).image t) := by
    rw [disjoint_left]
    intro T hj ht'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
    exact no ((mem_powersetCard.mp (mem_filter.mp hj).1).1 (ht i (mem_range.mp hi)).1)
  have inc : J ∪ (range m).image t ⊆ ((apRangeZ a d (n+1)).powersetCard k).filter P := by
    intro T h
    rcases mem_union.mp h with hb|hb
    · obtain ⟨mem,p⟩ := mem_filter.mp hb
      obtain ⟨ss,sz⟩ := mem_powersetCard.mp mem
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ss.trans sub,sz⟩,p⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (ht i (mem_range.mp hi)).2
  have bd := card_le_card inc
  rw [card_union_of_disjoint dj,card_image_of_injective _ inj,card_range] at bd
  exact bd

lemma lower3 {d : ℕ} (hd : 0 < d) (a : ℤ) (n : ℕ) :
    gBound n ≤ (ap3SubsetsZ (apRangeZ a d n)).card := by
  induction n generalizing a with
  | zero => rw [gBound_zero]; exact Nat.zero_le _
  | succ n ih =>
    rw [g_succ]
    refine (Nat.add_le_add (ih (a+d)) (le_refl (n/2))).trans ?_
    let t (i : ℕ) : Finset ℤ := {a,a+↑((i+1)*d),a+2*↑((i+1)*d)}
    apply ap_lower_step hd n t
    · intro i hi
      have hs := Nat.mul_pos (Nat.succ_pos i) hd
      refine ⟨by simp [t],mk_mem_ap3SubsetsZ hs ?_ ?_ ?_⟩
      · simpa using mem_apRangeZ_idx a d (n+1) 0 (by omega)
      · have h := mem_apRangeZ_idx a d (n+1) (1*(i+1)) (by omega)
        convert h using 1 <;> push_cast <;> ring
      · have h := mem_apRangeZ_idx a d (n+1) (2*(i+1)) (by omega)
        convert h using 1 <;> push_cast <;> ring
    · intro i j eq
      have h (x y : ℕ) (e : t x = t y) : x ≤ y := by
        have hm : a+2*↑((x+1)*d) ∈ t y := e ▸ (by simp [t] : a+2*↑((x+1)*d) ∈ t x)
        simp only [t,mem_insert,mem_singleton] at hm
        have : (x+1)*d ≤ (y+1)*d := by omega
        exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_right this hd)
      exact le_antisymm (h i j eq) (h j i eq.symm)

lemma lower4 {d : ℕ} (hd : 0 < d) (a : ℤ) (n : ℕ) :
    quadMax n ≤ (ap4SubsetsZ (apRangeZ a d n)).card := by
  induction n generalizing a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [quad_succ]
    refine (Nat.add_le_add (ih (a+d)) (le_refl (n/3))).trans ?_
    let t (i : ℕ) : Finset ℤ := {a,a+↑((i+1)*d),a+2*↑((i+1)*d),a+3*↑((i+1)*d)}
    apply ap_lower_step hd n t
    · intro i hi
      have hs := Nat.mul_pos (Nat.succ_pos i) hd
      refine ⟨by simp [t],mk_mem_ap4SubsetsZ hs ?_ ?_ ?_ ?_⟩
      · simpa using mem_apRangeZ_idx a d (n+1) 0 (by omega)
      · have h := mem_apRangeZ_idx a d (n+1) (1*(i+1)) (by omega)
        convert h using 1 <;> push_cast <;> ring
      · have h := mem_apRangeZ_idx a d (n+1) (2*(i+1)) (by omega)
        convert h using 1 <;> push_cast <;> ring
      · have h := mem_apRangeZ_idx a d (n+1) (3*(i+1)) (by omega)
        convert h using 1 <;> push_cast <;> ring
    · intro i j eq
      have h (x y : ℕ) (e : t x = t y) : x ≤ y := by
        have hm : a+3*↑((x+1)*d) ∈ t y := e ▸ (by simp [t] : a+3*↑((x+1)*d) ∈ t x)
        simp only [t,mem_insert,mem_singleton] at hm
        have : (x+1)*d ≤ (y+1)*d := by omega
        exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_right this hd)
      exact le_antisymm (h i j eq) (h j i eq.symm)

lemma triple_bound (S : Finset ℤ) : (ap3SubsetsZ S).card ≤ gBound S.card := by
  rw [ap3SubsetsZ_card_eq_sum_L3, ← sum_L3_bound_eq_gBound S]
  exact sumN_le_sumN S (fun _ hy => L3Set_card_le hy)

def fee (n : ℕ) : ℤ := (gBound (n-1) : ℤ) - quadMax n

lemma fee_bound {S : Finset ℤ} (sz : 2 ≤ S.card) : fee S.card ≤ f4Z S := by
  have a := triple_bound S
  have b := quad_bound S
  have e := choose_two_eq_gBound_pair (S.card-2)
  rw [show S.card-2+2 = S.card by omega,show S.card-2+1=S.card-1 by omega] at e
  rw [f4Z,card_powersetCard,fee]
  omega

lemma ap_exact {S : Finset ℤ} (sz : 2 ≤ S.card) (ap : IsAP S) :
    f4Z S = fee S.card ∧ (ap4SubsetsZ S).card = quadMax S.card := by
  obtain ⟨_,a,d,hd,h⟩ := ap
  have lo3 := lower3 hd a S.card
  have lo4 := lower4 hd a S.card
  change S = apRangeZ a d S.card at h
  rw [← h] at lo3 lo4
  have bd := fee_bound sz
  have e := choose_two_eq_gBound_pair (S.card-2)
  rw [show S.card-2+2 = S.card by omega,show S.card-2+1=S.card-1 by omega] at e
  refine ⟨le_antisymm ?_ bd,le_antisymm (quad_bound S) lo4⟩
  rw [f4Z,card_powersetCard,fee]
  omega

end
end Erdos272ShortInt
end

section
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section

lemma q_formula {n : ℕ} (hn : 2 ≤ n) :
    6*(quadMax n : ℤ) = ((n:ℤ)-1)*(n-2) - (if n%3=0 then 2 else 0) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [quad_succ]
    simp only [Nat.cast_add,Nat.cast_one]
    have h : ((n:ℤ) = 3*↑(n/3) ∧ n%3 = 0 ∧ (n+1)%3 ≠ 0) ∨
        ((n:ℤ) = 3*↑(n/3) + 1 ∧ n%3 ≠ 0 ∧ (n+1)%3 ≠ 0) ∨
        ((n:ℤ) = 3*↑(n/3) + 2 ∧ n%3 ≠ 0 ∧ (n+1)%3 = 0) := by omega
    rcases h with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
    · rw [if_pos f] at ih
      rw [if_neg g]
      linarith
    · rw [if_neg f] at ih
      rw [if_neg g]
      linarith
    · rw [if_neg f] at ih
      rw [if_pos g]
      linarith

lemma g_estimate (x : ℕ) :
    ((x:ℤ)*x-1 ≤ 4*(gBound (x+1):ℤ)) ∧ 4*(gBound (x+1):ℤ) ≤ (x:ℤ)*x := by
  induction x using Nat.twoStepInduction with
  | zero => rw [gBound_one]; decide
  | one => rw [g_succ,gBound_one]; decide
  | more x h _ =>
    rw [show x+2+1=x+1+2 by omega,gBound_step_two]
    push_cast
    constructor <;> linarith

lemma g_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((n:ℤ)-2)*(n-2)-1 ≤ 4*(gBound (n-1):ℤ) ∧ 4*(gBound (n-1):ℤ) ≤ ((n:ℤ)-2)*(n-2) := by
  have h := g_estimate (n-2)
  rw [show n-2+1=n-1 by omega, Int.ofNat_sub hn] at h
  exact h

lemma fee_increase {n : ℕ} (h : 7 ≤ n) : fee n < fee (n+1) := by
  unfold fee
  rw [Nat.add_sub_cancel,quad_succ]
  have e : gBound n = gBound (n-1) + (n-1)/2 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using g_succ (n-1)
  omega

lemma fee_six : fee 6 = 1 ∧ fee 7 = 1 := by
  norm_num [fee,show gBound 5 = 4 by
    rw [show 5=3+2 by rfl,gBound_step_two,show 3=1+2 by rfl,gBound_step_two,gBound_one],
    show gBound 6 = 6 by
      rw [show 6=4+2 by rfl,gBound_step_two,show 4=2+2 by rfl,gBound_step_two,
        show 2=0+2 by rfl,gBound_step_two,gBound_zero],quadMax]

lemma fee_strict {p n : ℕ} (hp : 6 ≤ p) (hpn : p < n) (hn : 8 ≤ n) :
    fee p < fee n := by
  have mono : StrictMonoOn fee (Set.Ici 7) := by
    intro a ha b hb' lt
    clear hb'
    change 7 ≤ a at ha
    induction b,lt using Nat.le_induction with
    | base => exact fee_increase ha
    | succ b hb ih => exact lt_trans ih (fee_increase (by omega))
  by_cases h : p = 6
  · rw [h,fee_six.1,← fee_six.2]
    exact mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega)) hn
  exact mono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hpn

def slope (m : ℕ) : ℤ := (m : ℤ) - if m%3 = 0 then 1 else 2

lemma slope_min {m : ℕ} (hm : 12 ≤ m) : 10 ≤ slope m := by unfold slope; split <;> omega

lemma slope_upper {m : ℕ} (hm : 12 ≤ m) :
    (slope m - 3) * (quadMax m : ℤ) ≤ 2*slope m * fee m := by
  have q := q_formula (show 2 ≤ m by omega)
  have g := (g_bounds (show 2 ≤ m by omega)).1
  have t := slope_min hm
  have h : (slope m - 1) * (((m:ℤ)-1)*(m-2) - (if m%3=0 then 2 else 0)) ≤
      slope m * (((m:ℤ)-2)*(m-2)-1) := by
    unfold slope
    split <;> linarith
  rw [← q] at h
  have k := h.trans (mul_le_mul_of_nonneg_left g (by omega))
  unfold fee
  linarith

lemma slope_lower {m p : ℕ} (hm : 12 ≤ m) (hp : 6 ≤ p) (gap : p + 3 ≤ m) :
    2*slope m * fee p < (slope m - 3) * (quadMax p : ℤ) := by
  have q := q_formula (show 2 ≤ p by omega)
  have g := (g_bounds (show 2 ≤ p by omega)).2
  have t := slope_min hm
  have h : slope m * (((p:ℤ)-2)*(p-2)) <
      (slope m - 1) * (((p:ℤ)-1)*(p-2) - (if p%3=0 then 2 else 0)) := by
    split
    · have he : (p:ℤ) + 2 ≤ slope m := by unfold slope; split <;> omega
      by_cases pe : p = 6
      · subst p
        norm_num
        linarith
      have pn : (9:ℤ) ≤ p := by omega
      linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (p:ℤ)-4 by omega)]
    · have he : (p:ℤ) + 1 ≤ slope m := by unfold slope; split <;> omega
      linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (p:ℤ)-2 by omega)]
  rw [← q] at h
  have k := lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (by omega : 0 ≤ slope m)) h
  unfold fee
  linarith

end
end Erdos272ShortInt
end

section
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section

abbrev Sets := Finset (Finset ℤ)

/-- Two incomparable traces can overlap in three points once their union
has at least twelve. Nested traces have no overlap restriction. -/
def Spaced (R : Sets) : Prop :=
  ∀ P ∈ R, ∀ T ∈ R, ¬ P ⊆ T → ¬ T ⊆ P →
    (P ∩ T).card ≤ 3 ∧ ((P ∪ T).card ≤ 11 → (P ∩ T).card ≤ 2)

lemma spaced_mono {R C : Sets} (sp : Spaced R) (sub : C ⊆ R) : Spaced C :=
  fun P hp T ht => sp P (sub hp) T (sub ht)

lemma fee_pos {m : ℕ} (h : 6 ≤ m) : 0 < fee m := by
  by_cases sm : m ≤ 7
  · rcases (show m=6 ∨ m=7 by omega) with rfl|rfl <;> simp [fee_six.1,fee_six.2]
  have e := fee_strict (p:=6) (n:=m) le_rfl (by omega) (by omega)
  rw [fee_six.1] at e
  omega

lemma multi_fit {S : Finset ℤ} {C : Sets}
    (ap : ∀ P ∈ C, IsAP P)
    (big : ∀ P ∈ C, 6 ≤ P.card)
    (sub : ∀ P ∈ C, P ⊆ S)
    (overlap : ∀ P ∈ C, ∀ T ∈ C, P ≠ T →
      (P ∩ T).card ≤ 3 ∧ (S.card ≤ 11 → (P ∩ T).card ≤ 2))
    (many : 1 < C.card) :
    (∑ P ∈ C, fee P.card) < fee S.card := by
  have other (P) (hp : P ∈ C) : ∃ T ∈ C, P ≠ T := by
    obtain ⟨X,hx,Y,hy,ne⟩ := one_lt_card.mp many
    by_cases e : P = X
    · exact ⟨Y,hy,e.symm ▸ ne⟩
    exact ⟨X,hx,e⟩
  have gap (P) (hp : P ∈ C) :
      P.card+3 ≤ S.card ∧ (S.card ≤ 11 → P.card+4 ≤ S.card) := by
    obtain ⟨T,ht,ne⟩ := other P hp
    have sz := big T ht
    have u := card_le_card (union_subset (sub P hp) (sub T ht))
    have e := card_union_add_card_inter P T
    obtain ⟨a,b⟩ := overlap P hp T ht ne
    constructor
    · omega
    intro sm
    have := b sm
    omega
  obtain ⟨P,hp,T,ht,ne⟩ := one_lt_card.mp many
  by_cases sm : S.card ≤ 11
  · have whole : C = {P,T} := by
      apply Subset.antisymm _ (insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr ht⟩)
      intro U hu
      by_contra miss
      simp only [mem_insert,mem_singleton,not_or] at miss
      have h1 := (overlap U hu P hp miss.1).2 sm
      have h2 := (overlap U hu T ht miss.2).2 sm
      have h3 := (overlap P hp T ht ne).2 sm
      have h4 := card_union_le (U ∩ P) (U ∩ T)
      rw [← inter_union_distrib_left] at h4
      have h5 := card_union_add_card_inter U (P ∪ T)
      have h6 := card_union_add_card_inter P T
      have h7 := card_le_card (union_subset (sub U hu) (union_subset (sub P hp) (sub T ht)))
      have := big U hu
      have := big P hp
      have := big T ht
      omega
    have small (U) (hu : U ∈ C) : fee U.card = 1 := by
      have := (gap U hu).2 sm
      have := big U hu
      rcases (show U.card = 6 ∨ U.card = 7 by omega) with e|e
      · rw [e,fee_six.1]
      · rw [e,fee_six.2]
    have lp := (gap P hp).2 sm
    have p := big P hp
    have e := fee_increase (n:=7) le_rfl
    have f := fee_strict (p:=8) (n:=S.card) (by decide) (by omega) (by omega)
    rw [whole,sum_pair ne,small P hp,small T ht]
    rw [fee_six.2,show 7+1=8 by rfl] at e
    omega
  have cnt : ∑ U ∈ C, quadMax U.card ≤ quadMax S.card := by
    have dj : (C : Set (Finset ℤ)).PairwiseDisjoint ap4SubsetsZ := by
      intro X hx Y hy diff
      apply disjoint_left.mpr
      intro q hqx hqy
      obtain ⟨ix,cx⟩ := mem_powersetCard.mp (mem_filter.mp hqx).1
      have iy := (mem_powersetCard.mp (mem_filter.mp hqy).1).1
      have := card_le_card (subset_inter ix iy)
      have := (overlap X hx Y hy diff).1
      omega
    have inc : C.biUnion ap4SubsetsZ ⊆ ap4SubsetsZ S := by
      intro q hq
      obtain ⟨X,hx,h⟩ := mem_biUnion.mp hq
      obtain ⟨c,r⟩ := mem_filter.mp h
      obtain ⟨i,j⟩ := mem_powersetCard.mp c
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨i.trans (sub X hx),j⟩,r⟩
    have le := (card_le_card inc).trans (quad_bound S)
    rw [card_biUnion dj] at le
    rw [sum_congr (g := fun U => (ap4SubsetsZ U).card) rfl (fun U hu =>
      (ap_exact (show 2 ≤ U.card by have := big U hu; omega) (ap U hu)).2.symm)]
    exact le
  have large : 12 ≤ S.card := by omega
  have a := slope_min large
  have b : ∑ U ∈ C, (quadMax U.card : ℤ) ≤ (quadMax S.card : ℤ) := by exact_mod_cast cnt
  apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ 2*slope S.card)
  apply lt_of_lt_of_le _ (slope_upper large)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left b (by omega : 0 ≤ slope S.card-3))
  rw [mul_sum,mul_sum]
  exact sum_lt_sum_of_nonempty ⟨P,hp⟩ fun U hu => slope_lower large (big U hu) (gap U hu).1

end
end Erdos272ShortInt
end

section
/-!
Distribute an integral incidence weight over long intersections, starting
from the smallest ones. The maximal proper subtraces pay for all their
descendants. No column is counted twice in a single four-term packing.
-/
open Finset
open scoped Classical
namespace Erdos272ShortInt
noncomputable section

def peaks (R : Sets) (S : Finset ℤ) : Sets :=
  R.filter fun P => P ⊆ S ∧ ∀ T ∈ R, T ⊆ S → P ⊆ T → T = P

lemma under_peak {R : Sets} {S U : Finset ℤ} (h : U ∈ R) (inc : U ⊆ S) :
    ∃ T ∈ peaks R S, U ⊆ T := by
  let C := R.filter fun T => U ⊆ T ∧ T ⊆ S
  obtain ⟨T,ht,mx⟩ := C.exists_max_image Finset.card
    ⟨U,mem_filter.mpr ⟨h,Subset.refl _,inc⟩⟩
  obtain ⟨hm,a,b⟩ := mem_filter.mp ht
  refine ⟨T,mem_filter.mpr ⟨hm,b,?_⟩,a⟩
  intro W hw hs ht'
  exact (eq_of_subset_of_card_le ht' (mx W (mem_filter.mpr ⟨hw,a.trans ht',hs⟩))).symm

lemma hits_peaks {R : Sets} (S : Finset ℤ) {Q : List (Finset ℤ)}
    (mem : ∀ T ∈ Q, T ∈ R) :
    hits Q S ≤ ∑ P ∈ peaks R S, hits Q P := by
  induction Q with
  | nil => simp [hits]
  | cons T Q ih =>
    have e (X) : hits (T::Q) X = (if T ⊆ X then 1 else 0) + hits Q X := by simp [hits]
    simp only [e, sum_add_distrib]
    apply add_le_add _ (ih (fun U hu => mem U (by simp [hu])))
    by_cases t : T ⊆ S
    · obtain ⟨U,hu,inc⟩ := under_peak (mem T (by simp)) t
      have bd := single_le_sum
        (f:=fun P => if T ⊆ P then (1 : ℤ) else 0)
        (fun _ _ => by split <;> omega) hu
      simpa only [if_pos inc,if_pos t] using bd
    rw [if_neg t]
    exact sum_nonneg fun _ _ => by split <;> omega

lemma hits_limit {S : Finset ℤ} {R : Sets} {Q : List (Finset ℤ)}
    (sp : Spaced (R.filter (· ⊆ S))) (ap : ∀ P ∈ R, IsAP P)
    (big : ∀ P ∈ R, 6 ≤ P.card)
    (mem : ∀ T ∈ Q, T ∈ R)
    (val : ∀ T ∈ R, hits Q T = fee T.card)
    (sz : 6 ≤ S.card) (no : S ∉ R) :
    hits Q S ≤ fee S.card ∧ (S.card ≠ 7 → hits Q S < fee S.card) := by
  let C := peaks R S
  have m : C ⊆ R := filter_subset _ _
  have s (P) (hp : P ∈ C) := (mem_filter.mp hp).2.1
  have bound : hits Q S ≤ ∑ P ∈ C, fee P.card := by
    apply (hits_peaks S mem).trans
    exact le_of_eq (sum_congr rfl fun U hu => val U (m hu))
  by_cases many : 1 < C.card
  · have e : (∑ P ∈ C, fee P.card) < fee S.card := by
      apply multi_fit (fun _ hu => ap _ (m hu)) (fun _ hu => big _ (m hu)) s _ many
      intro X hx Y hy ne
      have i := sp X (mem_filter.mpr ⟨m hx,s X hx⟩) Y (mem_filter.mpr ⟨m hy,s Y hy⟩)
        (fun h => ne ((mem_filter.mp hx).2.2 Y (m hy) (s Y hy) h).symm)
        (fun h => ne ((mem_filter.mp hy).2.2 X (m hx) (s X hx) h))
      exact ⟨i.1,fun sm => i.2 ((card_le_card (union_subset (s X hx) (s Y hy))).trans sm)⟩
    exact ⟨bound.trans e.le,fun _ => lt_of_le_of_lt bound e⟩
  by_cases empty : C = ∅
  · rw [empty,sum_empty] at bound
    exact ⟨bound.trans (fee_pos sz).le,fun _ => lt_of_le_of_lt bound (fee_pos sz)⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨U,eq⟩ := card_eq_one.mp (show C.card = 1 by omega)
  have hu : U ∈ C := eq.symm ▸ (mem_singleton_self U)
  have small := big U (m hu)
  have lt : U.card < S.card := lt_of_le_of_ne (card_le_card (s U hu)) (fun e =>
    no ((eq_of_subset_of_card_le (s U hu) e.ge) ▸ (m hu)))
  rw [eq,sum_singleton] at bound
  by_cases seven : S.card = 7
  · rw [show U.card=6 by omega,fee_six.1] at bound
    exact ⟨by rw [seven,fee_six.2]; exact bound, fun h => (h seven).elim⟩
  have t := lt_of_le_of_lt bound (fee_strict small lt (by omega))
  exact ⟨t.le,fun _ => t⟩

theorem assign_columns (R : Sets) (sp : ∀ S ∈ R, Spaced (R.filter (· ⊆ S))) (ap : ∀ P ∈ R, IsAP P)
    (big : ∀ P ∈ R, 6 ≤ P.card) :
    ∃ Q : List (Finset ℤ), (∀ T ∈ Q, T ∈ R) ∧
      (∀ T ∈ R, hits Q T = fee T.card) ∧ (∀ T ∈ R, T.card ≠ 7 → T ∈ Q) := by
  induction R using Finset.strongInductionOn
  · rename_i R ih
    by_cases emp : R = ∅
    · exact ⟨[],by simp [emp]⟩
    obtain ⟨X,hx,mx⟩ := R.exists_max_image Finset.card (nonempty_iff_ne_empty.mpr emp)
    have sub := erase_subset X R
    have s (S) (hs : S ∈ R) : Spaced ((R.erase X).filter (· ⊆ S)) :=
      spaced_mono (sp S hs) (filter_subset_filter _ sub)
    have a : ∀ P ∈ R.erase X, IsAP P := fun _ h => ap _ (sub h)
    have b : ∀ P ∈ R.erase X, 6 ≤ P.card := fun _ h => big _ (sub h)
    obtain ⟨Q,mem,val,pos⟩ := ih (R.erase X) (erase_ssubset hx) (fun S h => s S (sub h)) a b
    have lim := hits_limit (s X hx) a b mem val (big X hx) (notMem_erase X R)
    let n := (fee X.card - hits Q X).toNat
    have nn : (n : ℤ) = fee X.card - hits Q X := Int.toNat_of_nonneg (sub_nonneg.mpr lim.1)
    have e (U : Finset ℤ) (k : ℕ) :
        hits (List.replicate k X ++ Q) U = (if X ⊆ U then (k : ℤ) else 0) + hits Q U := by
      induction k with
      | zero => simp
      | succ k ih' =>
        rw [List.replicate_succ,List.cons_append]
        have head (L) : hits (X::L) U = (if X ⊆ U then 1 else 0) + hits L U := by simp [hits]
        rw [head,ih']
        split <;> omega
    refine ⟨List.replicate n X ++ Q, ?_, ?_, ?_⟩
    · intro T ht
      rcases List.mem_append.mp ht with h|h
      · have eq := (List.mem_replicate.mp h).2
        simpa [eq] using hx
      exact sub (mem T h)
    · intro T ht
      rw [e]
      by_cases eq : T = X
      · subst T
        rw [if_pos (Subset.refl _)]
        omega
      have no : ¬ X ⊆ T := fun inc => eq (eq_of_subset_of_card_le inc (mx T ht)).symm
      rw [if_neg no,zero_add,val T (mem_erase.mpr ⟨eq,ht⟩)]
    · intro T ht ns
      by_cases eq : T = X
      · subst T
        have := lim.2 ns
        exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
      exact List.mem_append_right _ (pos T (mem_erase.mpr ⟨eq,ht⟩) ns)

lemma hit_witness {S : Finset ℤ} {Q : List (Finset ℤ)}
    (h : 0 < hits Q S) : ∃ T ∈ Q, T ⊆ S := by
  by_contra! hno
  have empty : hits Q S = 0 := by
    unfold hits
    have e : (Q.map fun T => if T ⊆ S then (1:ℤ) else 0) = Q.map (fun _ => (0:ℤ)) :=
      List.map_congr_left (fun T ht => if_neg (hno T ht))
    rw [e]
    simp
  omega

def traces (F : Sets) : Sets :=
  (famUnion F).powerset.filter fun P =>
    6 ≤ P.card ∧ ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∩ B = P

lemma trace_iff {F : Sets} {P : Finset ℤ} :
    P ∈ traces F ↔ 6 ≤ P.card ∧ ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∩ B = P := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  obtain ⟨_,A,ha,B,_,_,rfl⟩ := h
  intro x hx
  exact mem_biUnion.mpr ⟨A,ha,(mem_inter.mp hx).1⟩

theorem spaced_certificate {F : Sets}
    (legal : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → IsAP (A ∩ B))
    (sp : ∀ S ∈ F, Spaced ((traces F).filter (· ⊆ S)))
    (small : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A.card ≤ 7 → B.card ≤ 7 → (A ∩ B).card ≤ 5) :
    ∃ Q, TraceCertificate F Q := by
  have ap (P) (hp : P ∈ traces F) : IsAP P := by
    obtain ⟨_,A,ha,B,hb,ne,rfl⟩ := trace_iff.mp hp
    exact legal A ha B hb ne
  have big (P) (hp : P ∈ traces F) : 6 ≤ P.card := (trace_iff.mp hp).1
  have internal (P) (hp : P ∈ traces F) : Spaced ((traces F).filter (· ⊆ P)) := by
    obtain ⟨_,A,ha,B,_,_,rfl⟩ := trace_iff.mp hp
    apply spaced_mono (sp A ha)
    intro U hu
    obtain ⟨m,i⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨m,i.trans inter_subset_left⟩
  obtain ⟨Q,mem,val,piv⟩ := assign_columns _ internal ap big
  have hQ : ∀ T ∈ Q, 6 ≤ T.card := fun T ht => big T (mem T ht)
  refine ⟨Q,hQ,?_,?_,?_⟩
  · intro A ha B hb ne
    have h := legal A ha B hb ne
    by_cases l : 6 ≤ (A ∩ B).card
    · exact (ap_exact (by omega) h).1.trans
        (val _ (trace_iff.mpr ⟨l,A,ha,B,hb,ne,rfl⟩)).symm
    rw [hits_empty_of_small hQ (by omega : (A ∩ B).card ≤ 5)]
    exact (f4Z_eq_zero_iff_isAP_and_card_le_five h.1).mpr ⟨h,by omega⟩
  · intro S hs
    by_cases l : 6 ≤ S.card
    · apply le_trans _ (fee_bound (by omega))
      by_cases h : S ∈ traces F
      · exact (val S h).le
      exact (hits_limit (sp S hs) ap big mem val l h).1
    rw [hits_empty_of_small hQ (by omega : S.card ≤ 5)]
    exact f4Z_nonneg S
  · intro S hs sz eq
    by_cases cut : S.card ≤ 7
    · obtain ⟨T,ht,sub⟩ := hit_witness (Q:=Q) (S:=S)
        (by rw [← eq]; exact f4Z_pos_of_six_le_card sz)
      refine ⟨T,ht,sub,?_⟩
      intro U hu sub' _ ne
      by_contra! bd
      have := small S hs U hu ne.symm cut (bd.trans cut)
      have := card_le_card (subset_inter sub sub')
      have := hQ T ht
      omega
    have tr : S ∈ traces F := by
      by_contra no
      have h := (hits_limit (sp S hs) ap big mem val sz no).2 (by omega)
      exact h.not_ge (eq ▸ fee_bound (by omega : 2 ≤ S.card))
    refine ⟨S,piv S tr (by omega),Subset.refl _,?_⟩
    intro U _ inc _ ne
    exact lt_of_le_of_ne (card_le_card inc)
      (fun e => ne (eq_of_subset_of_card_le inc e.ge).symm)

end
end Erdos272ShortInt
end

section
open Finset Erdos272ShortInt OMA.S_arxiv_2607_23004
open scoped Classical
namespace E272H3

/-- A two- or three-row obstruction. Only distinct members are used.
A triple has two incomparable long intersections with a common triple of points. -/
def Knot (e : Family) : Prop :=
  (∃ S T : Row, S ≠ T ∧ S.card ≤ 7 ∧ T.card ≤ 7 ∧ 6 ≤ (S ∩ T).card ∧ e = {S,T}) ∨
  ∃ S T U : Row, 6 ≤ (S ∩ T).card ∧ 6 ≤ (S ∩ U).card ∧
    ¬ S ∩ T ⊆ S ∩ U ∧ ¬ S ∩ U ⊆ S ∩ T ∧ 3 ≤ ((S ∩ T) ∩ (S ∩ U)).card ∧ e = {S,T,U}

def Clean (B : Family) : Prop := ∀ e ⊆ B, ¬ Knot e

lemma lift_mono {S T : Row} (h : S ⊆ T) : liftRow S ⊆ liftRow T := image_mono _ h

lemma arm {F : Sets} {S P T : Finset ℤ} (hp : P ∈ traces F)
    (sub : P ⊆ S) (miss : ¬ T ⊆ P) :
    ∃ X ∈ F, P ⊆ S ∩ X ∧ ¬ T ⊆ S ∩ X := by
  obtain ⟨_,A,ha,B,hb,_,rfl⟩ := trace_iff.mp hp
  by_cases inc : T ⊆ S ∩ A
  · exact ⟨B,hb,subset_inter sub inter_subset_right,
      fun h => miss (subset_inter (inc.trans inter_subset_right) (h.trans inter_subset_right))⟩
  exact ⟨A,ha,subset_inter sub inter_subset_left,inc⟩

lemma clean_spaced {B : Family} (good : Clean B) :
    ∀ S ∈ liftFam B, Spaced ((traces (liftFam B)).filter (· ⊆ S)) := by
  intro S hs P hp T ht a b
  obtain ⟨pm,ps⟩ := mem_filter.mp hp
  obtain ⟨tm,ts⟩ := mem_filter.mp ht
  obtain ⟨X,hx,px,nt⟩ := arm pm ps b
  obtain ⟨Y,hy,ty,np⟩ := arm tm ts a
  suffices bd : (P ∩ T).card ≤ 2 from ⟨by omega,fun _ => bd⟩
  by_contra! large
  have lx := le_trans (trace_iff.mp pm).1 (card_le_card px)
  have ly := le_trans (trace_iff.mp tm).1 (card_le_card ty)
  have lxy := le_trans large (card_le_card (inter_subset_inter px ty))
  obtain ⟨s,hS,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
  simp only [liftInter,liftCard] at lx ly lxy px ty np nt
  apply good {s,x,y} (insert_subset_iff.mpr ⟨hS,insert_subset_iff.mpr
    ⟨hX,singleton_subset_iff.mpr hY⟩⟩)
  exact Or.inr ⟨s,x,y,lx,ly,fun h => np (px.trans (lift_mono h)),
    fun h => nt (ty.trans (lift_mono h)),lxy,rfl⟩

lemma clean_certificate {N : ℕ} {A B : Family} (h : IsArithInterFamily N A)
    (sub : B ⊆ A) (good : Clean B) : ∃ Q, TraceCertificate (liftFam B) Q := by
  refine spaced_certificate ?_ (clean_spaced good) ?_
  · intro X hx Y hy ne
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
    rw [liftInter]
    exact liftAP (h.2 x (sub hX) y (sub hY) (fun e => ne (congrArg liftRow e)))
  · intro X hx Y hy ne sx sy
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
    simp only [liftInter,liftCard] at sx sy ⊢
    by_contra! lg
    exact good {x,y} (insert_subset_iff.mpr ⟨hX,singleton_subset_iff.mpr hY⟩)
      (Or.inl ⟨x,y,fun e => ne (congrArg liftRow e),sx,sy,lg,rfl⟩)

/-- There is no upper limit on either the number or length of intersections. -/
theorem clean_bound {N : ℕ} {A B : Family} (h : IsArithInterFamily N A)
    (ns : ¬ ∃ c : ℕ, ∀ S ∈ A, c ∈ S) (sub : B ⊆ A) (good : Clean B) :
    B.card ≤ (pairs B).card + 1 := by
  obtain ⟨_,q⟩ := clean_certificate h sub good
  exact certified_subfamily h ns sub q

end E272H3
end

open Finset
theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R2_H2_R1.H1 := by
  intro N A h ns B sub small cross
  apply E272H3.clean_bound h ns sub
  intro e inc k
  rcases k with ⟨S,T,ne,a,b,c,rfl⟩ | ⟨S,T,U,a,b,x,y,c,rfl⟩
  · have := small S (inc (by simp)) T (inc (by simp)) ne a b
    omega
  · have := cross S (inc (by simp)) T (inc (by simp)) U (inc (by simp)) a b x y
    omega
