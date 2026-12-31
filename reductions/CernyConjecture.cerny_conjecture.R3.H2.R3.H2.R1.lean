import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R3

/-
Reduction of `CernyConjecture.cerny_conjecture.R3.H2.R3.H2` (small complements `0 < |D| < n / 2`
in the reset-distance one-sided cut formulation of the Černý conjecture for `n ≥ 7`).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. All Černý-satisfying reset-height functions (`h Finset.univ ≤ (n - 1)^2`), where `F = ∅`
   satisfies `F.card < D.card` and `B Fᶜ` (`Fᶜ = Finset.univ`).
2. Multi-step admissible pullback contraction from `D`: via the exact complement identity
   `w.foldr pre Xᶜ = (w.foldr pre X)ᶜ`, we prove `h (w.foldr pre X)ᶜ ≤ h Xᶜ + w.length` for
   every admissible word `w : List (Fin n → Fin n)`. Whenever `(w.foldr pre D).card < D.card`
   and `w.length ≤ n * (D.card - (w.foldr pre D).card)` (in particular, any word of length `≤ n`
   strictly contracting `D`, or missing the unique state of `D` when `|D| = 1`), `F = w.foldr pre D`
   unconditionally satisfies `F.card < D.card` and `B Fᶜ`.
3. Multi-step admissible pullback contraction from `E`: whenever `(w.foldr pre E).card < E.card`
   and `h Eᶜ + w.length ≤ h Dᶜ + n * (E.card - (w.foldr pre E).card)`, `F = w.foldr pre E`
   unconditionally satisfies `F.card < D.card` and `B Fᶜ`.

The surviving extremal obstruction is then split cleanly into the singleton-complement regime
(`D.card = 1`, where every admissible word of length `≤ n` must hit the unique state of `D`)
and the multi-element small-complement regime (`2 ≤ D.card`).
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3_H2_R1

open Finset

private lemma pre_compl_eq {n : ℕ} (f : Fin n → Fin n) (X : Finset (Fin n)) :
    univ.filter (fun i => f i ∈ Xᶜ) = (univ.filter (fun i => f i ∈ X))ᶜ := by
  ext i
  simp

private lemma foldr_pre_compl_eq {n : ℕ} (w : List (Fin n → Fin n)) (X : Finset (Fin n)) :
    w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) Xᶜ =
    (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) X)ᶜ := by
  induction w with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldr_cons, ih, pre_compl_eq]

private lemma pre_image_subset {n : ℕ} (f : Fin n → Fin n) (X : Finset (Fin n)) :
    (univ.filter (fun i => f i ∈ X)).image f ⊆ X := by
  intro y hy
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩
  exact (mem_filter.mp hx).2

private lemma h_pre_le {n : ℕ} (h : Finset (Fin n) → ℕ) (mon : Monotone h)
    (f : Fin n → Fin n) (hf : ∀ T, h T ≤ h (T.image f) + 1) (X : Finset (Fin n)) :
    h (univ.filter (fun i => f i ∈ X)) ≤ h X + 1 :=
  le_trans (hf _) (Nat.add_le_add_right (mon (pre_image_subset f X)) 1)

private lemma h_foldr_pre_compl_le {n : ℕ} (h : Finset (Fin n) → ℕ) (mon : Monotone h)
    (w : List (Fin n → Fin n)) (hw : ∀ f ∈ w, ∀ T, h T ≤ h (T.image f) + 1)
    (X : Finset (Fin n)) :
    h (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) X)ᶜ ≤ h Xᶜ + w.length := by
  rw [← foldr_pre_compl_eq]
  induction w with
  | nil => simp
  | cons f rest ih =>
    have hf : ∀ T, h T ≤ h (T.image f) + 1 := hw f List.mem_cons_self
    have hrest : ∀ g ∈ rest, ∀ T, h T ≤ h (T.image g) + 1 :=
      fun g hg => hw g (List.mem_cons_of_mem f hg)
    have h1 := h_pre_le h mon f hf (rest.foldr (fun g Y => univ.filter (fun i => g i ∈ Y)) Xᶜ)
    have h2 := ih hrest
    simp only [List.foldr_cons, List.length_cons]
    omega

private lemma sq_sub_one_add_two_mul (n : ℕ) (hn : 1 ≤ n) :
    (n - 1) ^ 2 + 2 * n = 1 + n * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left, pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private lemma affordable_compl_of_drop {n : ℕ} (h : Finset (Fin n) → ℕ) (D F : Finset (Fin n))
    (hBD : h Dᶜ + 2 * n ≤ 1 + n * Dᶜ.card) (hFD : F.card < D.card)
    (hdrop : h Fᶜ ≤ h Dᶜ + n * (D.card - F.card)) :
    h Fᶜ + 2 * n ≤ 1 + n * Fᶜ.card := by
  have hDc : Dᶜ.card = n - D.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hFc : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hDle : D.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ D
  have hcard_eq : Dᶜ.card + (D.card - F.card) = Fᶜ.card := by omega
  have hmul : n * Dᶜ.card + n * (D.card - F.card) = n * Fᶜ.card := by
    rw [← Nat.mul_add, hcard_eq]
  omega

/-- Extremal singleton-complement case (`|D| = 1`, `(n - 1)^2 < h univ`, every admissible word
of length `≤ n` hits the unique state of `D`, and no budget-preserving contraction from `E`). -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    (n-1)^2 < h Finset.univ →
    let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
    let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
    let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
    ∀ D E : Finset (Fin n), D.card = 1 → B Dᶜ →
      E.card = 1 → h Eᶜ ≤ h Dᶜ + (n-2) →
      (∃ f, A f ∧ 1 < (pre f E).card) →
      (∀ f g, A f → A g → 1 ≤ (pre g (pre f E)).card) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        w.length ≤ n → 1 ≤ (w.foldr pre D).card) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        h Eᶜ + w.length ≤ h Dᶜ + n → 1 ≤ (w.foldr pre E).card) →
      ∃ F : Finset (Fin n), F.card < 1 ∧ B Fᶜ

/-- Extremal multi-element small-complement case (`2 ≤ |D| < n / 2`, `(n - 1)^2 < h univ`,
and no budget-preserving multi-step pullback contraction from `D` or `E`). -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    (n-1)^2 < h Finset.univ →
    let A := fun f : Fin n → Fin n => ∀ T, h T ≤ h (T.image f) + 1
    let B := fun S : Finset (Fin n) => h S + 2*n ≤ 1 + n*S.card
    let pre := fun (f : Fin n → Fin n) (T : Finset (Fin n)) => univ.filter (fun i => f i ∈ T)
    ∀ D E : Finset (Fin n), 2 ≤ D.card → 2*D.card < n → B Dᶜ →
      E.card = D.card → h Eᶜ ≤ h Dᶜ + (n-2) →
      (∃ f, A f ∧ E.card < (pre f E).card) →
      (∀ f g, A f → A g → E.card ≤ (pre g (pre f E)).card) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        w.length ≤ n * (D.card - (w.foldr pre D).card) → D.card ≤ (w.foldr pre D).card) →
      (∀ w : List (Fin n → Fin n), (∀ f ∈ w, A f) →
        h Eᶜ + w.length ≤ h Dᶜ + n * (E.card - (w.foldr pre E).card) →
        E.card ≤ (w.foldr pre E).card) →
      ∃ F : Finset (Fin n), F.card < D.card ∧ B Fᶜ

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3.H2 := by
  intro h1 h2 n hn h zero mon bd step rank
  dsimp only
  intro D E hDpos hDhalf hBD hED hEh hgrow hdual
  by_cases hcerny : h Finset.univ ≤ (n - 1) ^ 2
  · refine ⟨∅, ?_, ?_⟩
    · simpa using hDpos
    · simp only [Finset.compl_empty, Finset.card_univ, Fintype.card_fin]
      have heq := sq_sub_one_add_two_mul n (by omega)
      omega
  have hgt : (n - 1) ^ 2 < h Finset.univ := Nat.lt_of_not_ge hcerny
  by_cases hDcon : ∃ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) ∧
      w.length ≤ n * (D.card - (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card) ∧
      (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card < D.card
  · rcases hDcon with ⟨w, hw, hlen, hlt⟩
    let F := w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D
    have hFle : h Fᶜ ≤ h Dᶜ + w.length := h_foldr_pre_compl_le h mon w hw D
    exact ⟨F, hlt, affordable_compl_of_drop h D F hBD hlt (le_trans hFle (Nat.add_le_add_left hlen _))⟩
  have hnoD : ∀ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
      w.length ≤ n * (D.card - (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card) →
      D.card ≤ (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card := by
    intro w hw hlen
    by_contra hlt
    exact hDcon ⟨w, hw, hlen, Nat.lt_of_not_ge hlt⟩
  by_cases hEcon : ∃ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) ∧
      h Eᶜ + w.length ≤ h Dᶜ + n * (E.card - (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card) ∧
      (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card < E.card
  · rcases hEcon with ⟨w, hw, hlen, hlt⟩
    let F := w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E
    have hFle : h Fᶜ ≤ h Eᶜ + w.length := h_foldr_pre_compl_le h mon w hw E
    change F.card < E.card at hlt
    have hFD : F.card < D.card := by omega
    have hdrop : h Fᶜ ≤ h Dᶜ + n * (D.card - F.card) := by
      have hsub : E.card - F.card = D.card - F.card := by omega
      change h Eᶜ + w.length ≤ h Dᶜ + n * (E.card - F.card) at hlen
      rw [hsub] at hlen
      omega
    exact ⟨F, hFD, affordable_compl_of_drop h D F hBD hFD hdrop⟩
  have hnoE : ∀ w : List (Fin n → Fin n),
      (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
      h Eᶜ + w.length ≤ h Dᶜ + n * (E.card - (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card) →
      E.card ≤ (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card := by
    intro w hw hlen
    by_contra hlt
    exact hEcon ⟨w, hw, hlen, Nat.lt_of_not_ge hlt⟩
  by_cases hcard1 : D.card = 1
  · have hE1 : E.card = 1 := by omega
    have hgrow1 : ∃ f : Fin n → Fin n,
        (∀ U, h U ≤ h (U.image f) + 1) ∧ 1 < (univ.filter (fun i => f i ∈ E)).card := by
      rcases hgrow with ⟨f, hf, hlt⟩
      exact ⟨f, hf, by omega⟩
    have hdual1 : ∀ f g : Fin n → Fin n,
        (∀ U, h U ≤ h (U.image f) + 1) → (∀ U, h U ≤ h (U.image g) + 1) →
        1 ≤ (univ.filter (fun i => g i ∈ univ.filter (fun i => f i ∈ E))).card := by
      intro f g hf hg
      have := hdual f g hf hg
      omega
    have hnoD1 : ∀ w : List (Fin n → Fin n),
        (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
        w.length ≤ n →
        1 ≤ (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card := by
      intro w hw hlen
      by_contra hlt
      have h0 : (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card = 0 := by omega
      have hbound : w.length ≤ n * (D.card - (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) D).card) := by
        rw [hcard1, h0]
        simpa using hlen
      have := hnoD w hw hbound
      omega
    have hnoE1 : ∀ w : List (Fin n → Fin n),
        (∀ f ∈ w, ∀ U, h U ≤ h (U.image f) + 1) →
        h Eᶜ + w.length ≤ h Dᶜ + n →
        1 ≤ (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card := by
      intro w hw hlen
      by_contra hlt
      have h0 : (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card = 0 := by omega
      have hbound : h Eᶜ + w.length ≤ h Dᶜ + n * (E.card - (w.foldr (fun f Y => univ.filter (fun i => f i ∈ Y)) E).card) := by
        rw [hE1, h0]
        simpa using hlen
      have := hnoE w hw hbound
      omega
    obtain ⟨F, hF1, hBF⟩ := h1 n hn h zero mon bd step rank hgt D E hcard1 hBD hE1 hEh
      hgrow1 hdual1 hnoD1 hnoE1
    exact ⟨F, by omega, hBF⟩
  · exact h2 n hn h zero mon bd step rank hgt D E (by omega) hDhalf hBD hED hEh
      hgrow hdual hnoD hnoE

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R3_H2_R1
